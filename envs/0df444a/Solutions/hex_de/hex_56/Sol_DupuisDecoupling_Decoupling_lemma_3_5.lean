-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:14:28.615426+00:00
-- url     : https://prove2.me/submissions/75184fa2-4b32-4b2a-ab7c-f9da948e5d68

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal
set_option autoImplicit false
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

theorem dupA2_quad {m n : Type} [Fintype m] [Fintype n] (C : Matrix m n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Cᴴ * C) *ᵥ x) = ∑ r, ((‖(C *ᵥ x) r‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

/-- `tr_{h'} (Bᴴ B) ⊗ 1 = Gᴴ G` with `G (((r, m), k'), (j, l)) = B r (j, m) [k' = l]`. -/
theorem dupA2_G {h h' : Type} [Fintype h] [Fintype h'] [DecidableEq h] [DecidableEq h']
    (B : Matrix (h × h') (h × h') ℂ) :
    WildeQIT.partialTraceRight (Bᴴ * B) ⊗ₖ (1 : Matrix h' h' ℂ) =
      (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0)ᴴ *
      (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, WildeQIT.partialTraceRight, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true, mul_one]
    have inner : ∀ (r : h × h') (m : h'), ∑ k' : h',
        star (if k' = k then B r (i, m) else 0) * (if k' = k then B r (j, m) else 0) =
        star (B r (i, m)) * B r (j, m) := by
      intro r m
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact Finset.sum_comm
  · simp only [hkl, if_false, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero
      (fun _ _ => Finset.sum_eq_zero (fun k' _ => ?_))))
    by_cases h1 : k' = k
    · subst h1; simp [hkl]
    · simp [h1]

theorem dupA2_main {h h' : Type} [Fintype h] [Fintype h'] [DecidableEq h] [DecidableEq h']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) :
    (((Fintype.card h' : ℕ) : ℂ) • (WildeQIT.partialTraceRight M ⊗ₖ (1 : Matrix h' h' ℂ))
      - M).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose, dupA2_G]
  set G := (Matrix.of fun (p : ((h × h') × h') × h') (q : h × h') =>
        if p.2 = q.2 then B p.1.1 (q.1, p.1.2) else 0) with hG
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub ?_ (Matrix.isHermitian_conjTranspose_mul_self B)
    exact (Matrix.isHermitian_conjTranspose_mul_self G).smul (by simp [IsSelfAdjoint])
  · intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, dupA2_quad,
      dupA2_quad]
    -- the inequality, per row `r` of `B`
    have hBx : ∀ r, (B *ᵥ x) r = ∑ k, (G *ᵥ x) ((r, k), k) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hG, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have key : ∀ r, ‖(B *ᵥ x) r‖ ^ 2 ≤
        (Fintype.card h' : ℝ) * ∑ m, ∑ k, ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
      intro r
      rw [hBx]
      calc ‖∑ k, (G *ᵥ x) ((r, k), k)‖ ^ 2
          ≤ (∑ k, ‖(G *ᵥ x) ((r, k), k)‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (Fintype.card h' : ℝ) * ∑ k, ‖(G *ᵥ x) ((r, k), k)‖ ^ 2 := by
            have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset h'))
              (f := fun k => ‖(G *ᵥ x) ((r, k), k)‖)
            simpa using this
        _ ≤ (Fintype.card h' : ℝ) * ∑ m, ∑ k, ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
            gcongr with k
            exact Finset.single_le_sum (f := fun k₁ => ‖(G *ᵥ x) ((r, k), k₁)‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ k)
    have e : ∑ p : ((h × h') × h') × h', ‖(G *ᵥ x) p‖ ^ 2 =
        ∑ r : h × h', ∑ m : h', ∑ k : h', ‖(G *ᵥ x) ((r, m), k)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsum : ∑ r, ‖(B *ᵥ x) r‖ ^ 2 ≤
        (Fintype.card h' : ℝ) * ∑ p : ((h × h') × h') × h', ‖(G *ᵥ x) p‖ ^ 2 := by
      rw [e, Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _ => key r)
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (by linarith)

theorem dup_trace_mul_nonneg {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace.re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  have e : (Rᴴ * R * (Cᴴ * C)).trace = ((R * Cᴴ) * (R * Cᴴ)ᴴ).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  exact (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose (R * Cᴴ)).trace_nonneg).1

theorem dup_frob {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (X ^ 2).trace.re = ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  rw [sq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have : X q p = star (X p q) := by
    rw [← Matrix.conjTranspose_apply, hX.eq]
  rw [this, show star (X p q) = (starRingEnd ℂ) (X p q) from rfl, Complex.mul_conj']
  norm_cast

open DupuisDecoupling.Decoupling in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ξ : Matrix (A × B) (A × B) ℂ) (hξ : ξ.PosSemidef) (hξ0 : ξ ≠ 0) :
    1 / (Fintype.card A : ℝ) ≤ (ξ ^ 2).trace.re / ((QFairEx.ptraceLeft ξ) ^ 2).trace.re ∧
      (ξ ^ 2).trace.re / ((QFairEx.ptraceLeft ξ) ^ 2).trace.re ≤ (Fintype.card A : ℝ) := by
  set ξB := QFairEx.ptraceLeft ξ with hξB
  have hBH : ξB.IsHermitian := by
    ext k l
    simp only [hξB, QFairEx.ptraceLeft, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Matrix.conjTranspose_apply, hξ.isHermitian.eq]
  have T1 := dup_frob ξ hξ.isHermitian
  have T2 := dup_frob ξB hBH
  -- the swapped matrix and the operator inequality `ξ ≤ |A| (1 ⊗ ξ_B)`
  set ξ' : Matrix (B × A) (B × A) ℂ := ξ.submatrix Prod.swap Prod.swap with hξ'
  have hξ'psd : ξ'.PosSemidef := hξ.submatrix _
  have hP := dupA2_main ξ' hξ'psd
  have hptr : WildeQIT.partialTraceRight ξ' = ξB := by
    ext k l; simp [hξ', hξB, WildeQIT.partialTraceRight, QFairEx.ptraceLeft]
  rw [hptr] at hP
  have hnn := dup_trace_mul_nonneg ξ' _ hξ'psd hP
  have hK : (ξ' * (ξB ⊗ₖ (1 : Matrix A A ℂ))).trace = (ξB ^ 2).trace := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hξ', Matrix.submatrix_apply, Fintype.sum_prod_type, Prod.swap_prod_mk,
      mul_ite, mul_one, mul_zero, hξB,
      QFairEx.ptraceLeft, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [Finset.sum_ite_eq']
  have hSq : (ξ' * ξ').trace = (ξ ^ 2).trace := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, hξ', Matrix.submatrix_apply,
      Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.sum_comm]
  set d : ℝ := (Fintype.card A : ℝ) with hd
  have upper : (ξ ^ 2).trace.re ≤ d * (ξB ^ 2).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hK, hSq] at hnn
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at hnn
    linarith
  have cs : ∀ k l : B, ‖ξB k l‖ ^ 2 ≤ d * ∑ a, ‖ξ (a, k) (a, l)‖ ^ 2 := by
    intro k l
    calc ‖ξB k l‖ ^ 2 = ‖∑ a, ξ (a, k) (a, l)‖ ^ 2 := by simp [hξB, QFairEx.ptraceLeft]
      _ ≤ (∑ a, ‖ξ (a, k) (a, l)‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ d * ∑ a, ‖ξ (a, k) (a, l)‖ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset A))
          (f := fun a => ‖ξ (a, k) (a, l)‖)
        simpa [hd] using this
  have lower : (ξB ^ 2).trace.re ≤ d * (ξ ^ 2).trace.re := by
    rw [T1, T2]
    calc ∑ k, ∑ l, ‖ξB k l‖ ^ 2 ≤ ∑ k, ∑ l, d * ∑ a, ‖ξ (a, k) (a, l)‖ ^ 2 :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => cs k l))
      _ = d * ∑ a, ∑ k, ∑ l, ‖ξ (a, k) (a, l)‖ ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          exact (Finset.sum_congr rfl (fun k _ => Finset.sum_comm)).trans Finset.sum_comm
      _ ≤ d * ∑ p : A × B, ∑ q : A × B, ‖ξ p q‖ ^ 2 := by
          gcongr
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ => ?_))
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum (f := fun a' => ∑ l, ‖ξ (a, k) (a', l)‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ a)
  have hA : Nonempty A := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hξ0 (Matrix.ext fun p _ => isEmptyElim p.1)
  have dpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have T2pos : 0 < (ξB ^ 2).trace.re := by
    rw [T2]
    by_contra hle
    push Not at hle
    have hz : ∀ k l, ‖ξB k l‖ ^ 2 = 0 := by
      have h0 : ∑ k, ∑ l, ‖ξB k l‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
      intro k l
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by positivity))).mp h0 k (Finset.mem_univ k)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h1 l (Finset.mem_univ l)
    have hB0 : ξB = 0 := Matrix.ext fun k l => by
      have := hz k l
      simpa using this
    have htr : ξ.trace = ξB.trace := by
      simp only [Matrix.trace, Matrix.diag, hξB, QFairEx.ptraceLeft, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hB0, Matrix.trace_zero, hξ.trace_eq_zero_iff] at htr
    exact hξ0 htr
  constructor
  · rw [div_le_div_iff₀ dpos T2pos]
    linarith
  · rw [div_le_iff₀ T2pos]
    linarith
