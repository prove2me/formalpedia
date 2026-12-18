-- Prove2me | solution 1 for DeFinettiAnyDist.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:28.752823+00:00
-- url     : https://prove2.me/submissions/4897d975-895d-4201-848a-829428ca1269

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Theorems.hex_77.hex_f1.Thm_WildeQIT_Purification_exists_unitary_eq_mul_of_mul_conjTranspose_eq
import Theorems.hex_7a.hex_28.Thm_DeFinettiAnyDist_theorem_4
import Theorems.hex_fd.hex_a6.Thm_DeFinettiAnyDist_corollary_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

open DeFinettiAnyDist

namespace W62


section Perm

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {k : ℕ}

lemma permMat_conj_apply (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k → γ) (Fin k → γ) ℂ)
    (i j : Fin k → γ) :
    (permMat π * M * (permMat π)ᴴ : Matrix (Fin k → γ) (Fin k → γ) ℂ) i j = M (i ∘ π) (j ∘ π) := by
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply]
  have h1 : ∀ l, ∑ m, (if i = m ∘ π.symm then (1 : ℂ) else 0) * M m l = M (i ∘ π) l := by
    intro l
    rw [Finset.sum_eq_single (i ∘ π)]
    · rw [if_pos (by ext t; simp), one_mul]
    · intro m _ hm
      rw [if_neg, zero_mul]
      intro h; apply hm; rw [h]; ext t; simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (j ∘ π)]
  · rw [if_pos (by ext t; simp), star_one, mul_one]
  · intro l _ hl
    rw [if_neg, star_zero, mul_zero]
    intro h; apply hl; rw [h]; ext t; simp
  · simp

lemma permMat_conjTranspose_mul (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ)ᴴ * permMat π = 1 := by
  ext i j
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply, one_apply]
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, star_one, one_mul]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      ext t
      have := congrFun h' (π t)
      simpa using this
  · intro l _ hl
    rw [if_neg (fun h => hl h), star_zero, zero_mul]
  · simp

lemma permMat_mul_conjTranspose (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ) * (permMat π)ᴴ = 1 :=
  mul_eq_one_comm.mp (permMat_conjTranspose_mul π)

lemma permMat_mulVec_apply (π : Equiv.Perm (Fin k)) (f : (Fin k → γ) → ℂ) (i : Fin k → γ) :
    (permMat π *ᵥ f) i = f (i ∘ π) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i ∘ π)]
  · rw [if_pos (by ext t; simp)]
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h]; ext t; simp
  · simp

lemma tpow_perm (π : Equiv.Perm (Fin k)) (X : Matrix γ γ ℂ) :
    permMat π * tpow k X * (permMat π)ᴴ = tpow k X := by
  ext i j
  rw [permMat_conj_apply]
  simp only [tpow, Matrix.of_apply, Function.comp]
  exact Equiv.prod_comp π (fun t => X (i t) (j t))

/-- `U^π` commutes with any operator it fixes by conjugation. -/
lemma permMat_comm_of_conj (π : Equiv.Perm (Fin k)) (X : Matrix (Fin k → γ) (Fin k → γ) ℂ)
    (h : permMat π * X * (permMat π)ᴴ = X) : permMat π * X = X * permMat π := by
  calc permMat π * X = permMat π * X * ((permMat π)ᴴ * permMat π) := by
        rw [permMat_conjTranspose_mul, Matrix.mul_one]
    _ = (permMat π * X * (permMat π)ᴴ) * permMat π := by simp only [Matrix.mul_assoc]
    _ = X * permMat π := by rw [h]

end Perm

section Marg

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma ptraceSitesR_apply (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) (i j : Fin k → a) :
    ptraceSitesR M i j = ∑ x : Fin k → b, M (fun t => (i t, x t)) (fun t => (j t, x t)) := rfl

lemma ptraceSitesR_eq_sum (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR M = ∑ x : Fin k → b,
      M.submatrix (fun i t => (i t, x t)) (fun i t => (i t, x t)) := by
  ext i j
  rw [ptraceSitesR_apply, Matrix.sum_apply]
  rfl

lemma ptraceSitesR_psd {M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ} (hM : M.PosSemidef) :
    (ptraceSitesR M).PosSemidef := by
  rw [ptraceSitesR_eq_sum]
  exact Matrix.posSemidef_sum _ (fun x _ => hM.submatrix _)

lemma trace_ptraceSitesR (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    (ptraceSitesR M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceSitesR_apply]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (regroup a b k).symm (fun q => M q q)

lemma ptraceSitesR_state {M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ} (hM : IsState M) :
    IsState (ptraceSitesR M) :=
  ⟨ptraceSitesR_psd hM.1, by rw [trace_ptraceSitesR]; exact hM.2⟩

lemma ptraceSitesR_perm (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (permMat π * M * (permMat π)ᴴ) = permMat π * ptraceSitesR M * (permMat π)ᴴ := by
  ext i j
  rw [permMat_conj_apply, ptraceSitesR_apply, ptraceSitesR_apply]
  simp only [permMat_conj_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl b)) _ _ (fun x => rfl)

lemma ptraceSitesR_permInv {M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ} (hM : IsPermInvariant M) :
    IsPermInvariant (ptraceSitesR M) := by
  intro π
  rw [← ptraceSitesR_perm, hM π]

lemma ptraceSitesR_sub (M N : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (M - N) = ptraceSitesR M - ptraceSitesR N := by
  ext i j
  simp only [ptraceSitesR_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma ptraceSitesR_smul (c : ℂ) (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) :
    ptraceSitesR (c • M) = c • ptraceSitesR M := by
  ext i j
  simp only [ptraceSitesR_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma siteSplit_symm_apply {β : Type*} {n : ℕ} (hkn : k ≤ n) (u : Fin k → β) (v : Fin (n - k) → β)
    (s : Fin n) :
    (siteSplit β k n hkn).symm (u, v) s =
      Sum.elim u v (finSumFinEquiv.symm (finCongr (by omega : n = k + (n - k)) s)) := rfl

lemma siteSplit_symm_zip {n : ℕ} (hkn : k ≤ n) (i : Fin k → a) (x : Fin k → b)
    (z : Fin (n - k) → a) (y : Fin (n - k) → b) :
    (siteSplit (a × b) k n hkn).symm ((fun t => (i t, x t)), (fun t => (z t, y t))) =
      fun s => ((siteSplit a k n hkn).symm (i, z) s, (siteSplit b k n hkn).symm (x, y) s) := by
  funext s
  rw [siteSplit_symm_apply, siteSplit_symm_apply, siteSplit_symm_apply]
  rcases (finSumFinEquiv.symm (finCongr (by omega : n = k + (n - k)) s)) with c | c <;> rfl

lemma ptraceLast_apply' {β : Type*} [Fintype β] {n : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin n → β) (Fin n → β) ℂ) (i j : Fin k → β) :
    ptraceLast hkn M i j = ∑ y : Fin (n - k) → β,
      M ((siteSplit β k n hkn).symm (i, y)) ((siteSplit β k n hkn).symm (j, y)) := rfl

lemma ptraceSitesR_ptraceLast {n : ℕ} (hkn : k ≤ n) (M : Matrix (Fin n → a × b) (Fin n → a × b) ℂ) :
    ptraceSitesR (ptraceLast hkn M) = ptraceLast hkn (ptraceSitesR M) := by
  ext i j
  rw [ptraceSitesR_apply, ptraceLast_apply']
  simp only [ptraceLast_apply', ptraceSitesR_apply]
  -- LHS: Σ_x Σ_y ; split y into (z, y2)
  have hL : ∀ x : Fin k → b, ∑ y : Fin (n - k) → a × b,
      M ((siteSplit (a × b) k n hkn).symm ((fun t => (i t, x t)), y))
        ((siteSplit (a × b) k n hkn).symm ((fun t => (j t, x t)), y)) =
      ∑ z : Fin (n - k) → a, ∑ y2 : Fin (n - k) → b,
        M ((siteSplit (a × b) k n hkn).symm ((fun t => (i t, x t)), (fun t => (z t, y2 t))))
          ((siteSplit (a × b) k n hkn).symm ((fun t => (j t, x t)), (fun t => (z t, y2 t)))) := by
    intro x
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (regroup a b (n - k)).symm _).symm
  have hR : ∀ z : Fin (n - k) → a, ∑ w : Fin n → b,
      M (fun t => ((siteSplit a k n hkn).symm (i, z) t, w t))
        (fun t => ((siteSplit a k n hkn).symm (j, z) t, w t)) =
      ∑ x : Fin k → b, ∑ y2 : Fin (n - k) → b,
        M (fun t => ((siteSplit a k n hkn).symm (i, z) t, (siteSplit b k n hkn).symm (x, y2) t))
          (fun t => ((siteSplit a k n hkn).symm (j, z) t, (siteSplit b k n hkn).symm (x, y2) t)) := by
    intro z
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (siteSplit b k n hkn).symm
      (fun w => M (fun t => ((siteSplit a k n hkn).symm (i, z) t, w t))
        (fun t => ((siteSplit a k n hkn).symm (j, z) t, w t)))).symm
  simp_rw [hL, hR, siteSplit_symm_zip]
  exact Finset.sum_comm

end Marg

section MatInt

variable {Ω : Type*} [MeasurableSpace Ω]

lemma matInt_sub {m : Type*} (μ : Measure Ω) (F G : Ω → Matrix m m ℂ) (hF : MatIntegrable μ F)
    (hG : MatIntegrable μ G) : matInt μ (fun x => F x - G x) = matInt μ F - matInt μ G := by
  ext i j
  simp only [matInt, Matrix.of_apply, Matrix.sub_apply]
  exact integral_sub (hF i j) (hG i j)

lemma matInt_smul {m : Type*} (μ : Measure Ω) (c : ℂ) (F : Ω → Matrix m m ℂ) :
    matInt μ (fun x => c • F x) = c • matInt μ F := by
  ext i j
  simp only [matInt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

lemma matInt_ptraceSitesR {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {k : ℕ} (μ : Measure Ω) (F : Ω → Matrix (Fin k → a × b) (Fin k → a × b) ℂ)
    (hF : MatIntegrable μ F) :
    matInt μ (fun x => ptraceSitesR (F x)) = ptraceSitesR (matInt μ F) := by
  ext i j
  simp only [matInt, Matrix.of_apply, ptraceSitesR_apply]
  exact integral_finsetSum _ (fun x _ => hF _ _)

lemma matIntegrable_ptraceSitesR {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {k : ℕ} (μ : Measure Ω) (F : Ω → Matrix (Fin k → a × b) (Fin k → a × b) ℂ)
    (hF : MatIntegrable μ F) : MatIntegrable μ (fun x => ptraceSitesR (F x)) := by
  intro i j
  simp only [ptraceSitesR_apply]
  exact integrable_finsetSum _ (fun x _ => hF _ _)

lemma integral_star'' (μ : Measure Ω) (g : Ω → ℂ) :
    star (∫ a, g a ∂μ) = ∫ a, star (g a) ∂μ := (integral_conj).symm

/-- Integral of PSD-valued functions is PSD. -/
lemma matInt_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (A : Ω → Matrix ι ι ℂ)
    (hA : ∀ᵐ φ ∂μ, (A φ).PosSemidef) (hint : MatIntegrable μ A) :
    (matInt μ A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    show star (∫ x, A x j i ∂μ) = ∫ x, A x i j ∂μ
    rw [integral_star'' μ (fun x => A x j i)]
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    have := congrFun (congrFun hx.1 i) j
    simpa [conjTranspose_apply] using this
  · intro x
    have hq : star x ⬝ᵥ (matInt μ A *ᵥ x) = ∫ φ, star x ⬝ᵥ (A φ *ᵥ x) ∂μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl; intro i _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl; intro j _
          simp only [matInt, Matrix.of_apply]
          rw [integral_const_mul, integral_mul_const]
        · intro j _; exact ((hint i j).mul_const _).const_mul _
      · intro i _; exact integrable_finsetSum _ (fun j _ => ((hint i j).mul_const _).const_mul _)
    rw [hq]
    have hnn : ∀ᵐ φ ∂μ, 0 ≤ star x ⬝ᵥ (A φ *ᵥ x) := by
      filter_upwards [hA] with φ hφ
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hφ).2 x
    have hint' : Integrable (fun φ => star x ⬝ᵥ (A φ *ᵥ x)) μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        ((hint i j).mul_const _).const_mul _))
    rw [Complex.nonneg_iff]
    constructor
    · have h := integral_re hint'
      change ∫ a, (star x ⬝ᵥ (A a *ᵥ x)).re ∂μ = (∫ a, star x ⬝ᵥ (A a *ᵥ x) ∂μ).re at h
      rw [← h]
      apply integral_nonneg_of_ae
      filter_upwards [hnn] with φ hφ
      exact (Complex.nonneg_iff.mp hφ).1
    · have h := integral_im hint'
      change ∫ a, (star x ⬝ᵥ (A a *ᵥ x)).im ∂μ = (∫ a, star x ⬝ᵥ (A a *ᵥ x) ∂μ).im at h
      rw [← h]
      have : (fun φ => (star x ⬝ᵥ (A φ *ᵥ x)).im) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hnn] with φ hφ
        exact ((Complex.nonneg_iff.mp hφ).2).symm
      rw [integral_congr_ae this, integral_zero]

lemma matInt_map {Ω' : Type*} [MeasurableSpace Ω'] {m : Type*} (μ : Measure Ω) (f : Ω → Ω')
    (hf : AEMeasurable f μ) (G : Ω' → Matrix m m ℂ)
    (hG : ∀ i j, AEStronglyMeasurable (fun y => G y i j) (μ.map f)) :
    matInt (μ.map f) G = matInt μ (fun x => G (f x)) := by
  ext i j
  simp only [matInt, Matrix.of_apply]
  exact integral_map hf (hG i j)

lemma matIntegrable_map {Ω' : Type*} [MeasurableSpace Ω'] {m : Type*} (μ : Measure Ω) (f : Ω → Ω')
    (hf : AEMeasurable f μ) (G : Ω' → Matrix m m ℂ)
    (hG : ∀ i j, AEStronglyMeasurable (fun y => G y i j) (μ.map f))
    (hint : MatIntegrable μ (fun x => G (f x))) : MatIntegrable (μ.map f) G := by
  intro i j
  exact (integrable_map_measure (hG i j) hf).mpr (hint i j)

end MatInt

section Purif

open scoped MatrixOrder

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

lemma sqrt_perm (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) (hρ : ρ.PosSemidef) (hperm : IsPermInvariant ρ)
    (π : Equiv.Perm (Fin n)) :
    permMat π * CFC.sqrt ρ * (permMat π)ᴴ = CFC.sqrt ρ := by
  have h0 : 0 ≤ ρ := hρ.nonneg
  have hS : (CFC.sqrt ρ).PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  have h1 : (permMat π * CFC.sqrt ρ * (permMat π)ᴴ).PosSemidef :=
    hS.mul_mul_conjTranspose_same (permMat π)
  symm
  apply CFC.sqrt_unique
  · calc permMat π * CFC.sqrt ρ * (permMat π)ᴴ * (permMat π * CFC.sqrt ρ * (permMat π)ᴴ)
          = permMat π * (CFC.sqrt ρ * ((permMat π)ᴴ * permMat π) * CFC.sqrt ρ) * (permMat π)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [permMat_conjTranspose_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self ρ, hperm π]
  · exact h1.nonneg

/-- A permutation-invariant state has a symmetric purification on `(A × A)^n`. -/
lemma exists_sym_purif (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) (hρ : IsState ρ)
    (hperm : IsPermInvariant ρ) :
    ∃ Ψ : (Fin n → A × A) → ℂ, IsUnitVec Ψ ∧ IsSymVec Ψ ∧ ptraceSitesR (proj Ψ) = ρ := by
  have h0 : 0 ≤ ρ := hρ.1.nonneg
  set S := CFC.sqrt ρ with hSdef
  have hS : S.PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ
  have hSH : Sᴴ = S := hS.1
  have hSSH : S * Sᴴ = ρ := by rw [hSH, hSS]
  refine ⟨fun z => S (fun t => (z t).1) (fun t => (z t).2), ?_, ?_, ?_⟩
  · -- unit vector
    unfold IsUnitVec
    have htr : ρ.trace = 1 := hρ.2
    have hsum : (∑ z : Fin n → A × A, ‖S (fun t => (z t).1) (fun t => (z t).2)‖ ^ 2 : ℝ) =
        ∑ i : Fin n → A, ∑ x : Fin n → A, ‖S i x‖ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp (regroup A A n) (fun p => ‖S p.1 p.2‖ ^ 2))
    rw [hsum]
    have hc : ((∑ i : Fin n → A, ∑ x : Fin n → A, ‖S i x‖ ^ 2 : ℝ) : ℂ) = (S * Sᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro x _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hSSH, htr] at hc
    exact_mod_cast hc
  · -- symmetric
    intro π
    funext z
    rw [permMat_mulVec_apply]
    have := congrFun (congrFun (sqrt_perm ρ hρ.1 hperm π) (fun t => (z t).1)) (fun t => (z t).2)
    rw [permMat_conj_apply] at this
    exact this
  · -- marginal
    ext i j
    rw [ptraceSitesR_apply]
    rw [← hSSH]
    simp only [proj, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply]

end Purif






section PureRef

variable {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E]

lemma star_dot_self (φ : α → ℂ) (hφ : IsUnitVec φ) : star φ ⬝ᵥ φ = 1 := by
  unfold IsUnitVec at hφ
  simp only [dotProduct, Pi.star_apply]
  have : ∀ a, star (φ a) * φ a = ((‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hφ, Complex.ofReal_one]

lemma proj_mul_proj (φ : α → ℂ) (hφ : IsUnitVec φ) : proj φ * proj φ = proj φ := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec, star_dot_self φ hφ, one_smul]

lemma proj_herm (φ : α → ℂ) : (proj φ)ᴴ = proj φ := by
  unfold proj
  rw [conjTranspose_vecMulVec, star_star]

/-- If `Tr_E |φ''⟩⟨φ''| = |φ⟩⟨φ|` with `φ` a unit vector then `φ'' = φ ⊗ χ`. -/
lemma factor_of_marg (φ : α → ℂ) (hφ : IsUnitVec φ) (φ'' : α × E → ℂ)
    (h : ptraceR (proj φ'') = proj φ) :
    ∀ p : α × E, φ'' p = φ p.1 * ∑ b, star (φ b) * φ'' (b, p.2) := by
  set M : Matrix α E ℂ := Matrix.of fun a x => φ'' (a, x) with hMdef
  have hM : M * Mᴴ = proj φ := by
    rw [← h]; ext a b
    simp [M, ptraceR, proj, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
  set N := (1 - proj φ) * M with hNdef
  have hN : N * Nᴴ = 0 := by
    simp only [N, conjTranspose_mul]
    calc (1 - proj φ) * M * (Mᴴ * (1 - proj φ)ᴴ) = (1 - proj φ) * (M * Mᴴ) * (1 - proj φ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hM, conjTranspose_sub, conjTranspose_one, proj_herm, Matrix.sub_mul, Matrix.one_mul,
            proj_mul_proj φ hφ, sub_self, Matrix.zero_mul]
  have hN0 : N = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp hN
  intro p
  have := congrFun (congrFun hN0 p.1) p.2
  simp only [N, M, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, proj,
    vecMulVec_apply, Pi.star_apply, Matrix.of_apply, Matrix.zero_apply] at this
  rw [Finset.mul_sum]
  rw [sub_eq_zero] at this
  rw [this]
  apply Finset.sum_congr rfl; intro b _; ring

variable {k : ℕ}

/-- Slice of a vector on `(α × E)^k` at a fixed `E`-configuration `y`. -/
def sliceY (y : Fin k → E) : ((Fin k → α × E) → ℂ) →ₗ[ℂ] ((Fin k → α) → ℂ) where
  toFun v x := v (fun t => (x t, y t))
  map_add' u v := rfl
  map_smul' c v := rfl

lemma sliceY_apply (y : Fin k → E) (v : (Fin k → α × E) → ℂ) (x : Fin k → α) :
    sliceY y v x = v (fun t => (x t, y t)) := rfl

lemma sliceY_almostSet (r : ℕ) (φ : α → ℂ) (χ : E → ℂ) (y : Fin k → E) (v : (Fin k → α × E) → ℂ)
    (hv : v ∈ almostSet k r (fun p : α × E => φ p.1 * χ p.2)) :
    sliceY y v ∈ almostSet k r φ := by
  obtain ⟨π, w, rfl⟩ := hv
  refine ⟨π, fun u => (∏ s, χ ((siteSplit E (k - r) k (Nat.sub_le k r) (y ∘ π)).1 s)) *
    w (fun s => (u s, (siteSplit E (k - r) k (Nat.sub_le k r) (y ∘ π)).2 s)), ?_⟩
  funext x
  rw [sliceY_apply, permMat_mulVec_apply, permMat_mulVec_apply]
  simp only [phiTensorOmega, vkronSites, vtpow]
  rw [Finset.prod_mul_distrib]
  ring_nf
  rfl

lemma sliceY_span (r : ℕ) (φ : α → ℂ) (χ : E → ℂ) (y : Fin k → E) (v : (Fin k → α × E) → ℂ)
    (hv : v ∈ Submodule.span ℂ (almostSet k r (fun p : α × E => φ p.1 * χ p.2))) :
    sliceY y v ∈ Submodule.span ℂ (almostSet k r φ) := by
  have hle : Submodule.map (sliceY y) (Submodule.span ℂ (almostSet k r (fun p : α × E => φ p.1 * χ p.2)))
      ≤ Submodule.span ℂ (almostSet k r φ) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span (sliceY_almostSet r φ χ y u hu)
  exact hle (Submodule.mem_map_of_mem hv)

lemma sum_zip {β : Type*} [AddCommMonoid β] (F : (Fin k → α × E) → β) :
    ∑ q, F q = ∑ j : Fin k → α, ∑ x : Fin k → E, F (fun t => (j t, x t)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (regroup α E k).symm F).symm

lemma ptraceSitesR_mulVec (M : Matrix (Fin k → α × E) (Fin k → α × E) ℂ) (z : (Fin k → α) → ℂ) :
    ptraceSitesR M *ᵥ z = ∑ y : Fin k → E, sliceY y (M *ᵥ
      (fun q => if (fun t => (q t).2) = y then z (fun t => (q t).1) else 0)) := by
  funext i
  rw [Finset.sum_apply]
  simp only [sliceY_apply]
  have hq : ∀ y : Fin k → E, (M *ᵥ (fun q => if (fun t => (q t).2) = y then z (fun t => (q t).1) else 0))
      (fun t => (i t, y t)) = ∑ j, M (fun t => (i t, y t)) (fun t => (j t, y t)) * z j := by
    intro y
    simp only [mulVec, dotProduct]
    rw [sum_zip]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_eq_single y]
    · show M _ (fun t => (j t, y t)) * (if (fun t => y t) = y then z (fun t => j t) else 0) = _
      rw [if_pos rfl]
    · intro x _ hx
      show M _ (fun t => (j t, x t)) * (if (fun t => x t) = y then z (fun t => j t) else 0) = 0
      have hc : ¬ ((fun t => x t) = y) := hx
      rw [if_neg hc, mul_zero]
    · simp
  simp_rw [hq]
  simp only [mulVec, dotProduct, ptraceSitesR_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma suppIn_marg (r : ℕ) (φ : α → ℂ) (χ : E → ℂ) (M : Matrix (Fin k → α × E) (Fin k → α × E) ℂ)
    (hM : SuppIn M (Submodule.span ℂ (almostSet k r (fun p : α × E => φ p.1 * χ p.2)))) :
    SuppIn (ptraceSitesR M) (Submodule.span ℂ (almostSet k r φ)) := by
  rintro _ ⟨z, rfl⟩
  rw [Matrix.toLin'_apply, ptraceSitesR_mulVec]
  apply Submodule.sum_mem
  intro y _
  apply sliceY_span
  apply hM
  exact LinearMap.mem_range.mpr ⟨_, Matrix.toLin'_apply M _⟩

/-- (k r)-almost-iid along a pure state: the state itself is supported in `span 𝒱`. -/
theorem almostIID_pure_ref (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (h : IsAlmostIID k r (proj φ) X) :
    IsState X ∧ IsPermInvariant X ∧ SuppIn X (Submodule.span ℂ (almostSet k r φ)) := by
  obtain ⟨e, φ'', ρext, _, hpur, hst, hmarg, hperm, hsupp⟩ := h
  rw [← hmarg]
  refine ⟨ptraceSitesR_state hst, ptraceSitesR_permInv hperm, ?_⟩
  set χ : Fin e → ℂ := fun x => ∑ b, star (φ b) * φ'' (b, x) with hχ
  have hfac : φ'' = fun p => φ p.1 * χ p.2 := funext (factor_of_marg φ hφ φ'' hpur)
  have hsupp' : SuppIn ρext (Submodule.span ℂ (almostSet k r (fun p : α × Fin e => φ p.1 * χ p.2))) :=
    hfac ▸ hsupp
  exact suppIn_marg r φ χ ρext hsupp'

end PureRef






section Rot

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- Purifications of the same state on `A × E` are related by a unitary on `E`. -/
lemma rotate_purif (φ1 φ2 : A × E → ℂ) (h : ptraceR (proj φ1) = ptraceR (proj φ2)) :
    ∃ V : Matrix E E ℂ, Vᴴ * V = 1 ∧ ((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ φ1 = φ2 := by
  set M1 : Matrix A E ℂ := Matrix.of fun a x => φ1 (a, x) with hM1
  set M2 : Matrix A E ℂ := Matrix.of fun a x => φ2 (a, x) with hM2
  have e1 : M1 * M1ᴴ = ptraceR (proj φ1) := by
    ext a b; simp [M1, ptraceR, proj, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
  have e2 : M2 * M2ᴴ = ptraceR (proj φ2) := by
    ext a b; simp [M2, ptraceR, proj, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
  have hM : M2 * M2ᴴ = M1 * M1ᴴ := by rw [e1, e2, h]
  obtain ⟨U, hU, hUeq⟩ := WildeQIT.Purification.exists_unitary_eq_mul_of_mul_conjTranspose_eq M2 M1 hM
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU2 : U * Uᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hUU
  refine ⟨Uᵀ, ?_, ?_⟩
  · ext i j
    have h2 := congrFun (congrFun hUU2 j) i
    rw [Matrix.mul_apply] at h2
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, transpose_apply] at h2 ⊢
    rw [show (1 : Matrix E E ℂ) i j = (1 : Matrix E E ℂ) j i by simp [one_apply, eq_comm], ← h2]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  · funext p
    obtain ⟨a, x⟩ := p
    have := congrFun (congrFun hUeq a) x
    simp only [M1, M2, Matrix.mul_apply, Matrix.of_apply] at this
    rw [this]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul,
      one_mul, zero_mul, transpose_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl; intro y _; ring

variable {k : ℕ}

lemma tpow_mul (X Y : Matrix A A ℂ) : tpow k X * tpow k Y = tpow k (X * Y) := by
  ext i j
  simp only [mul_apply, tpow, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma tpow_conjTranspose (X : Matrix A A ℂ) : (tpow k X)ᴴ = tpow k Xᴴ := by
  ext i j
  simp only [conjTranspose_apply, tpow, Matrix.of_apply, star_prod]

lemma tpow_one : tpow k (1 : Matrix A A ℂ) = 1 := by
  ext i j
  simp only [tpow, Matrix.of_apply, one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma tpow_mulVec_vtpow (X : Matrix A A ℂ) (v : A → ℂ) : tpow k X *ᵥ vtpow k v = vtpow k (X *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, tpow, Matrix.of_apply, vtpow]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma siteSplit_symm_apply' {β : Type*} {n : ℕ} (hkn : k ≤ n) (u : Fin k → β) (v : Fin (n - k) → β)
    (s : Fin n) :
    (siteSplit β k n hkn).symm (u, v) s =
      Sum.elim u v (finSumFinEquiv.symm (finCongr (by omega : n = k + (n - k)) s)) := rfl

lemma siteSplit_apply' {β : Type*} {n : ℕ} (hkn : k ≤ n) (q : Fin n → β) :
    siteSplit β k n hkn q = (fun s => q ((finCongr (by omega : n = k + (n - k))).symm
      (finSumFinEquiv (Sum.inl s))), fun s => q ((finCongr (by omega : n = k + (n - k))).symm
      (finSumFinEquiv (Sum.inr s)))) := rfl

lemma prod_split {n : ℕ} (hkn : k ≤ n) (F : Fin n → ℂ) :
    ∏ t, F t = (∏ s : Fin k, F ((finCongr (by omega : n = k + (n - k))).symm (finSumFinEquiv (Sum.inl s)))) *
      ∏ s : Fin (n - k), F ((finCongr (by omega : n = k + (n - k))).symm (finSumFinEquiv (Sum.inr s))) := by
  rw [← Equiv.prod_comp ((finCongr (by omega : n = k + (n - k))).trans finSumFinEquiv.symm).symm,
    Fintype.prod_sum_type]
  rfl

lemma tpow_mulVec_vkronSites {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ} (hkn : k ≤ n)
    (X : Matrix β β ℂ) (x : (Fin k → β) → ℂ) (y : (Fin (n - k) → β) → ℂ) :
    tpow n X *ᵥ vkronSites hkn x y = vkronSites hkn (tpow k X *ᵥ x) (tpow (n - k) X *ᵥ y) := by
  funext i
  simp only [mulVec, dotProduct, vkronSites]
  rw [← Equiv.sum_comp (siteSplit β k n hkn).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro j1 _
  apply Finset.sum_congr rfl; intro j2 _
  simp only [Equiv.apply_symm_apply]
  have hp : tpow n X i ((siteSplit β k n hkn).symm (j1, j2)) =
      tpow k X (siteSplit β k n hkn i).1 j1 * tpow (n - k) X (siteSplit β k n hkn i).2 j2 := by
    simp only [tpow, Matrix.of_apply]
    rw [prod_split hkn]
    simp only [siteSplit_symm_apply', siteSplit_apply', Equiv.symm_apply_apply, Equiv.apply_symm_apply,
      finCongr_symm, finCongr_apply, Sum.elim_inl, Sum.elim_inr]
    simp
  rw [hp]; ring

variable (V : Matrix E E ℂ)

/-- `W^{⊗k}` with `W = 𝟙_A ⊗ V`. -/
noncomputable def rotT : Matrix (Fin k → A × E) (Fin k → A × E) ℂ := tpow k ((1 : Matrix A A ℂ) ⊗ₖ V)

lemma rotT_unitary (hV : Vᴴ * V = 1) : (rotT (k := k) (A := A) V)ᴴ * rotT V = 1 := by
  unfold rotT
  rw [tpow_conjTranspose, tpow_mul, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hV, Matrix.one_kronecker_one, tpow_one]

lemma rotT_apply (i i' : Fin k → A) (x y : Fin k → E) :
    rotT (k := k) (A := A) V (fun t => (i t, x t)) (fun t => (i' t, y t)) =
      (if i = i' then 1 else 0) * tpow k V x y := by
  simp only [rotT, tpow, Matrix.of_apply, kroneckerMap_apply, one_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : i = i'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ i' t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma rotT_mul_apply (M : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) (i : Fin k → A) (x : Fin k → E)
    (q : Fin k → A × E) :
    (rotT (k := k) (A := A) V * M) (fun t => (i t, x t)) q =
      ∑ y : Fin k → E, tpow k V x y * M (fun t => (i t, y t)) q := by
  rw [Matrix.mul_apply, sum_zip]
  simp_rw [rotT_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma rotTH_apply (i' : Fin k → A) (y : Fin k → E) (j : Fin k → A) (x : Fin k → E) :
    (rotT (k := k) (A := A) V)ᴴ (fun t => (i' t, y t)) (fun t => (j t, x t)) =
      (if j = i' then 1 else 0) * star (tpow k V x y) := by
  rw [conjTranspose_apply, rotT_apply]
  by_cases h : j = i' <;> simp [h]

lemma mul_rotT_H_apply (M : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) (p : Fin k → A × E)
    (j : Fin k → A) (x : Fin k → E) :
    (M * (rotT (k := k) (A := A) V)ᴴ) p (fun t => (j t, x t)) =
      ∑ y : Fin k → E, M p (fun t => (j t, y t)) * star (tpow k V x y) := by
  rw [Matrix.mul_apply, sum_zip]
  simp_rw [rotTH_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma ptraceSitesR_rotT (hV : Vᴴ * V = 1) (ρ : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) :
    ptraceSitesR (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ) = ptraceSitesR ρ := by
  have hVk : (tpow k V)ᴴ * tpow k V = 1 := by rw [tpow_conjTranspose, tpow_mul, hV, tpow_one]
  ext i j
  rw [ptraceSitesR_apply, ptraceSitesR_apply]
  simp_rw [mul_rotT_H_apply, rotT_mul_apply]
  -- Σ_x Σ_y' (Σ_y V x y ρ(i y, j y')) * star (V x y')
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ y' : Fin k → E, ∑ x : Fin k → E, ∑ y : Fin k → E,
      tpow k V x y * ρ (fun t => (i t, y t)) (fun t => (j t, y' t)) * star (tpow k V x y') =
      ρ (fun t => (i t, y' t)) (fun t => (j t, y' t)) := by
    intro y'
    rw [Finset.sum_comm]
    have : ∀ y : Fin k → E, ∑ x : Fin k → E,
        tpow k V x y * ρ (fun t => (i t, y t)) (fun t => (j t, y' t)) * star (tpow k V x y') =
        ρ (fun t => (i t, y t)) (fun t => (j t, y' t)) * ((tpow k V)ᴴ * tpow k V) y' y := by
      intro y
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [conjTranspose_apply]; ring
    simp_rw [this, hVk, one_apply]
    simp [eq_comm]
  simp_rw [key]

lemma rotT_mulVec_almostSet (r : ℕ) (φ : A × E → ℂ) (v : (Fin k → A × E) → ℂ)
    (hv : v ∈ almostSet k r φ) :
    rotT (k := k) (A := A) V *ᵥ v ∈ almostSet k r (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ φ) := by
  obtain ⟨π, w, rfl⟩ := hv
  refine ⟨π, tpow (k - (k - r)) ((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ w, ?_⟩
  have hc : permMat π * rotT (k := k) (A := A) V = rotT V * permMat π :=
    permMat_comm_of_conj π _ (tpow_perm π _)
  rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec]
  congr 1
  unfold phiTensorOmega rotT
  rw [tpow_mulVec_vkronSites, tpow_mulVec_vtpow]

lemma rotT_span (r : ℕ) (φ : A × E → ℂ) (v : (Fin k → A × E) → ℂ)
    (hv : v ∈ Submodule.span ℂ (almostSet k r φ)) :
    rotT (k := k) (A := A) V *ᵥ v ∈
      Submodule.span ℂ (almostSet k r (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ φ)) := by
  have hle : Submodule.map (Matrix.toLin' (rotT (k := k) (A := A) V))
      (Submodule.span ℂ (almostSet k r φ)) ≤
      Submodule.span ℂ (almostSet k r (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ φ)) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    rw [Matrix.toLin'_apply]
    exact Submodule.subset_span (rotT_mulVec_almostSet V r φ u hu)
  have := hle (Submodule.mem_map_of_mem hv)
  rwa [Matrix.toLin'_apply] at this

/-- Rotating an almost-iid extension by `(𝟙 ⊗ V)^{⊗k}`. -/
lemma rotate_ext (hV : Vᴴ * V = 1) (r : ℕ) (φ : A × E → ℂ)
    (ρ : Matrix (Fin k → A × E) (Fin k → A × E) ℂ) (hst : IsState ρ) (hperm : IsPermInvariant ρ)
    (hsupp : SuppIn ρ (Submodule.span ℂ (almostSet k r φ))) :
    IsState (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ) ∧
      IsPermInvariant (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ) ∧
      SuppIn (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ)
        (Submodule.span ℂ (almostSet k r (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ φ))) ∧
      ptraceSitesR (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ) = ptraceSitesR ρ := by
  have hU := rotT_unitary (k := k) (A := A) V hV
  refine ⟨⟨hst.1.mul_mul_conjTranspose_same _, ?_⟩, ?_, ?_, ptraceSitesR_rotT V hV ρ⟩
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]; exact hst.2
  · intro π
    have hc : permMat π * rotT (k := k) (A := A) V = rotT V * permMat π :=
      permMat_comm_of_conj π _ (tpow_perm π _)
    have hcH : (rotT (k := k) (A := A) V)ᴴ * (permMat π)ᴴ = (permMat π)ᴴ * (rotT V)ᴴ := by
      rw [← conjTranspose_mul, ← conjTranspose_mul, hc]
    calc permMat π * (rotT V * ρ * (rotT V)ᴴ) * (permMat π)ᴴ
        = (permMat π * rotT V) * ρ * ((rotT V)ᴴ * (permMat π)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = rotT V * (permMat π * ρ * (permMat π)ᴴ) * (rotT V)ᴴ := by
          rw [hc, hcH]; simp only [Matrix.mul_assoc]
      _ = rotT V * ρ * (rotT V)ᴴ := by rw [hperm π]
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.toLin'_apply, show (rotT (k := k) (A := A) V * ρ * (rotT V)ᴴ) *ᵥ z =
      rotT V *ᵥ (ρ *ᵥ ((rotT V)ᴴ *ᵥ z)) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    apply rotT_span V r φ
    exact hsupp (LinearMap.mem_range.mpr ⟨_, Matrix.toLin'_apply ρ _⟩)

end Rot




section FiberAvg
open ProbabilityTheory

/-- Abstract fiber averaging: a family `g` with `g φ ∈ C (f1 φ)` (closed convex fibers) is
replaced, after pushing `μ` forward along `F`, by a family `ω'` on the image whose values lie
in `C (π y)` (or are a fallback), with the same integral. -/
theorem fiber_average {Ω X Y E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f1 : Ω → X) (hf1 : Measurable f1) (F : Ω → Y) (hF : Measurable F) (π : Y → X) (hπ : Measurable π)
    (hFπ : ∀ᵐ φ ∂μ, π (F φ) = f1 φ)
    (C : X → Set E) (hCconv : ∀ x, Convex ℝ (C x)) (hCclosed : ∀ x, IsClosed (C x))
    (g : Ω → E) (hgm : AEStronglyMeasurable g μ) (hg : ∀ᵐ φ ∂μ, g φ ∈ C (f1 φ))
    (hgb : ∀ᵐ φ ∂μ, ‖g φ‖ ≤ 1) (fallback : Y → E) :
    ∃ ω' : Y → E, (∀ y, ω' y ∈ C (π y) ∨ ω' y = fallback y) ∧ Integrable ω' (μ.map F) ∧
      ∫ y, ω' y ∂(μ.map F) = ∫ φ, g φ ∂μ := by
  classical
  -- strongly measurable version
  set gt := hgm.mk g with hgt
  have hgt_sm : StronglyMeasurable gt := hgm.stronglyMeasurable_mk
  have hggt : g =ᵐ[μ] gt := hgm.ae_eq_mk
  -- the good set
  set Q : Ω → Prop := fun φ => g φ ∈ C (f1 φ) ∧ g φ = gt φ ∧ ‖g φ‖ ≤ 1 ∧ π (F φ) = f1 φ with hQ
  have hQae : ∀ᵐ φ ∂μ, Q φ := by
    filter_upwards [hg, hggt, hgb, hFπ] with φ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQae)
  set Gm : Set Ω := Nᶜ with hGm
  have hGmm : MeasurableSet Gm := hNm.compl
  have hGmQ : ∀ φ ∈ Gm, Q φ := by
    intro φ hφ
    by_contra hc
    exact hφ (hNsup hc)
  -- bounded measurable version
  set gb : Ω → E := Gm.indicator gt with hgb_def
  have hgb_sm : StronglyMeasurable gb := hgt_sm.indicator hGmm
  have hgb_bd : ∀ φ, ‖gb φ‖ ≤ 1 := by
    intro φ
    by_cases hφ : φ ∈ Gm
    · rw [hgb_def, Set.indicator_of_mem hφ]
      obtain ⟨_, h2, h3, _⟩ := hGmQ φ hφ
      rw [← h2]; exact h3
    · rw [hgb_def, Set.indicator_of_notMem hφ, norm_zero]; exact zero_le_one
  have hgb_eq : gb =ᵐ[μ] g := by
    have : ∀ᵐ φ ∂μ, φ ∈ Gm := by
      rw [ae_iff]
      simp only [Gm, Set.mem_compl_iff, not_not]
      exact measure_mono_null (fun x hx => hx) hN0
    filter_upwards [this] with φ hφ
    rw [hgb_def, Set.indicator_of_mem hφ]
    exact ((hGmQ φ hφ).2.1).symm
  -- joint measure and conditional kernel
  set ρJ : Measure (X × Ω) := μ.map (fun φ => (f1 φ, φ)) with hρJ
  have hjm : Measurable (fun φ => (f1 φ, φ)) := hf1.prodMk measurable_id
  have : IsProbabilityMeasure ρJ := Measure.isProbabilityMeasure_map hjm.aemeasurable
  set κ := ρJ.condKernel with hκ
  have hfst : ρJ.fst = μ.map f1 := Measure.fst_map_prodMk measurable_id
  -- the graph set
  set B : Set (X × Ω) := {p | p.2 ∈ Gm ∧ f1 p.2 = p.1} with hB
  have hBm : MeasurableSet B := by
    apply MeasurableSet.inter
    · exact measurable_snd hGmm
    · exact measurableSet_eq_fun (hf1.comp measurable_snd) measurable_fst
  have hρB : ρJ Bᶜ = 0 := by
    rw [hρJ, Measure.map_apply hjm hBm.compl]
    have : (fun φ => (f1 φ, φ)) ⁻¹' Bᶜ = Gmᶜ := by
      ext φ; simp [B]
    rw [this]
    simp only [Gm, compl_compl]
    exact hN0
  set ψ : X → ENNReal := fun x => κ x (Prod.mk x ⁻¹' Bᶜ) with hψ
  have hψm : Measurable ψ := Kernel.measurable_kernel_prodMk_left hBm.compl
  have hψae : ∀ᵐ x ∂ρJ.fst, ψ x = 0 := by
    have h1 : ∫⁻ x, κ x {y | (x, y) ∈ Bᶜ} ∂ρJ.fst = ρJ Bᶜ := Measure.lintegral_condKernel_mem hBm.compl
    rw [hρB] at h1
    have h2 := (lintegral_eq_zero_iff hψm).mp h1
    exact h2
  -- the fiber averages
  set H : X → E := fun x => ∫ φ, gb φ ∂κ x with hH
  have hH_sm : StronglyMeasurable H := hgb_sm.integral_kernel
  have hH_bd : ∀ x, ‖H x‖ ≤ 1 := by
    intro x
    have := norm_integral_le_of_norm_le_const (μ := κ x) (f := gb) (C := 1)
      (Filter.Eventually.of_forall hgb_bd)
    simpa using this
  have hHC : ∀ x, ψ x = 0 → H x ∈ C x := by
    intro x hx
    have hae : ∀ᵐ φ ∂κ x, (x, φ) ∈ B := by
      rw [ae_iff]
      exact hx
    apply (hCconv x).integral_mem (hCclosed x)
    · filter_upwards [hae] with φ hφ
      obtain ⟨hφG, hφx⟩ := hφ
      obtain ⟨h1, h2, _, _⟩ := hGmQ φ hφG
      rw [hgb_def, Set.indicator_of_mem hφG, ← h2]
      simp only at hφx
      rw [← hφx]; exact h1
    · exact Integrable.of_bound hgb_sm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hgb_bd)
  -- the new family
  refine ⟨fun y => if H (π y) ∈ C (π y) then H (π y) else fallback y, ?_, ?_, ?_⟩
  · intro y
    by_cases h : H (π y) ∈ C (π y)
    · left; simp only [if_pos h]; exact h
    · right; simp only [if_neg h]
  · -- integrable
    have hGoodY : ∀ᵐ y ∂(μ.map F), ψ (π y) = 0 := by
      have hms : MeasurableSet {y : Y | ψ (π y) = 0} := (hψm.comp hπ) (measurableSet_singleton 0)
      rw [ae_map_iff hF.aemeasurable hms]
      have h1 : ∀ᵐ φ ∂μ, ψ (f1 φ) = 0 := ae_of_ae_map hf1.aemeasurable (hfst ▸ hψae)
      filter_upwards [h1, hFπ] with φ h1 h2
      rw [h2]; exact h1
    have heq : (fun y => if H (π y) ∈ C (π y) then H (π y) else fallback y) =ᵐ[μ.map F]
        fun y => H (π y) := by
      filter_upwards [hGoodY] with y hy
      rw [if_pos (hHC _ hy)]
    refine Integrable.congr ?_ heq.symm
    exact Integrable.of_bound (hH_sm.comp_measurable hπ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun y => hH_bd _))
  · -- integral
    have hGoodY : ∀ᵐ y ∂(μ.map F), ψ (π y) = 0 := by
      have hms : MeasurableSet {y : Y | ψ (π y) = 0} := (hψm.comp hπ) (measurableSet_singleton 0)
      rw [ae_map_iff hF.aemeasurable hms]
      have h1 : ∀ᵐ φ ∂μ, ψ (f1 φ) = 0 := ae_of_ae_map hf1.aemeasurable (hfst ▸ hψae)
      filter_upwards [h1, hFπ] with φ h1 h2
      rw [h2]; exact h1
    have heq : (fun y => if H (π y) ∈ C (π y) then H (π y) else fallback y) =ᵐ[μ.map F]
        fun y => H (π y) := by
      filter_upwards [hGoodY] with y hy
      rw [if_pos (hHC _ hy)]
    rw [integral_congr_ae heq]
    rw [integral_map (f := fun y => H (π y)) hF.aemeasurable (hH_sm.comp_measurable hπ).aestronglyMeasurable]
    have h2 : (fun φ => H (π (F φ))) =ᵐ[μ] fun φ => H (f1 φ) := by
      filter_upwards [hFπ] with φ hφ; rw [hφ]
    rw [integral_congr_ae h2]
    rw [← integral_map hf1.aemeasurable hH_sm.aestronglyMeasurable, ← hfst]
    have hint : Integrable (fun p : X × Ω => gb p.2) ρJ :=
      Integrable.of_bound (hgb_sm.comp_measurable measurable_snd).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun p => hgb_bd _))
    have h3 := MeasureTheory.Measure.integral_condKernel (ρ := ρJ) hint
    simp only [H]
    rw [h3, hρJ, integral_map (f := fun p : X × Ω => gb p.2) hjm.aemeasurable
      (hgb_sm.comp_measurable measurable_snd).aestronglyMeasurable]
    exact integral_congr_ae hgb_eq

end FiberAvg




section Part1

/-- Diagonal entries / all entries of a state are bounded by one. -/
lemma state_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : IsState X)
    (i j : ι) : ‖X i j‖ ≤ 1 := by
  have hdiag : ∀ a, 0 ≤ X a a := fun a => hX.1.diag_nonneg
  have hre : ∀ a, 0 ≤ (X a a).re := fun a => (Complex.nonneg_iff.mp (hdiag a)).1
  have him : ∀ a, (X a a).im = 0 := fun a => ((Complex.nonneg_iff.mp (hdiag a)).2).symm
  have htr : ∑ b, (X b b).re = 1 := by
    have := congrArg Complex.re hX.2
    simpa [Matrix.trace, Complex.re_sum] using this
  have hle : ∀ a, (X a a).re ≤ 1 := by
    intro a
    rw [← htr]
    exact Finset.single_le_sum (f := fun b => (X b b).re) (fun b _ => hre b) (Finset.mem_univ a)
  have h2 := (hX.1.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h2
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hji : X j i = star (X i j) := by
    have := congrFun (congrFun hX.1.1 j) i
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
  have h3 := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, Complex.mul_re, him, mul_zero, sub_zero, Complex.ofReal_re] at h3
  have hn : 0 ≤ ‖X i j‖ := norm_nonneg _
  nlinarith [hre i, hre j, hle i, hle j, mul_le_one₀ (hle i) (hre j) (hle j)]

lemma state_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → ι → ℂ}
    (hX : IsState (Matrix.of X)) : ‖X‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  exact state_entry_le hX i j

lemma isClosed_psd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed {X : Matrix ι ι ℂ | X.PosSemidef} := by
  have : {X : Matrix ι ι ℂ | X.PosSemidef} = {X | Xᴴ = X} ∩ ⋂ v : ι → ℂ,
      ({X : Matrix ι ι ℂ | 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re} ∩ {X | (star v ⬝ᵥ (X *ᵥ v)).im = 0}) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun v => ⟨(h2 v).1, (h2 v).2.symm⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun v => ⟨(h2 v).1, (h2 v).2.symm⟩⟩
  rw [this]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · apply isClosed_iInter; intro v
    have hc : Continuous fun X : Matrix ι ι ℂ => star v ⬝ᵥ (X *ᵥ v) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    apply IsClosed.inter
    · exact isClosed_le continuous_const (Complex.continuous_re.comp hc)
    · exact isClosed_eq (Complex.continuous_im.comp hc) continuous_const

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {k : ℕ}

lemma isClosed_Dset (W : Submodule ℂ ((Fin k → γ) → ℂ)) :
    IsClosed {X : Matrix (Fin k → γ) (Fin k → γ) ℂ | IsState X ∧ IsPermInvariant X ∧ SuppIn X W} := by
  have e : {X : Matrix (Fin k → γ) (Fin k → γ) ℂ | IsState X ∧ IsPermInvariant X ∧ SuppIn X W} =
      ({X | X.PosSemidef} ∩ {X | X.trace = 1}) ∩
        ((⋂ π : Equiv.Perm (Fin k), {X | permMat π * X * (permMat π)ᴴ = X}) ∩
          ⋂ z : (Fin k → γ) → ℂ, {X | X *ᵥ z ∈ W}) := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, IsState, IsPermInvariant, SuppIn]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun z => h3 (LinearMap.mem_range.mpr ⟨z, Matrix.toLin'_apply X z⟩)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [Matrix.toLin'_apply]; exact h3 z
  rw [e]
  have hW : IsClosed (W : Set ((Fin k → γ) → ℂ)) := W.closed_of_finiteDimensional
  refine IsClosed.inter (IsClosed.inter isClosed_psd
    (isClosed_eq continuous_id.matrix_trace continuous_const)) (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter (fun π => isClosed_eq
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const) continuous_id)
  · exact isClosed_iInter (fun z => hW.preimage (continuous_id.matrix_mulVec continuous_const))

lemma isCompact_Dset (W : Submodule ℂ ((Fin k → γ) → ℂ)) :
    IsCompact {X : Matrix (Fin k → γ) (Fin k → γ) ℂ | IsState X ∧ IsPermInvariant X ∧ SuppIn X W} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_univ_pi
    (fun _ => isCompact_closedBall (0 : ℂ) 1))) (isClosed_Dset W)
  intro X hX
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro p q
  exact state_entry_le hX.1 p q

end Part1




section Part1b

open scoped MatrixOrder

variable {d k : ℕ}

/-- Every state on `Fin d` has a purification on `Fin d × Fin d`. -/
lemma exists_purif (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsState σ) :
    ∃ φ : Fin d × Fin d → ℂ, IsUnitVec φ ∧ ptraceR (proj φ) = σ := by
  have h0 : 0 ≤ σ := hσ.1.nonneg
  set S := CFC.sqrt σ with hSdef
  have hS : S.PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ
  have hSH : Sᴴ = S := hS.1
  have hSSH : S * Sᴴ = σ := by rw [hSH, hSS]
  refine ⟨fun p => S p.1 p.2, ?_, ?_⟩
  · unfold IsUnitVec
    have hc : ((∑ p : Fin d × Fin d, ‖S p.1 p.2‖ ^ 2 : ℝ) : ℂ) = (S * Sᴴ).trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro x _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hSSH, hσ.2] at hc
    exact_mod_cast hc
  · ext a b
    rw [← hSSH]
    simp only [ptraceR, proj, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply]

open Classical in
/-- A chosen purification of `σ` on `Fin d × Fin d` (if one exists). -/
noncomputable def purifOf (σ : Matrix (Fin d) (Fin d) ℂ) : Fin d × Fin d → ℂ :=
  if h : ∃ φ : Fin d × Fin d → ℂ, IsUnitVec φ ∧ ptraceR (proj φ) = σ then h.choose else 0

lemma purifOf_spec (σ : Matrix (Fin d) (Fin d) ℂ)
    (h : ∃ φ : Fin d × Fin d → ℂ, IsUnitVec φ ∧ ptraceR (proj φ) = σ) :
    IsUnitVec (purifOf σ) ∧ ptraceR (proj (purifOf σ)) = σ := by
  classical
  unfold purifOf
  rw [dif_pos h]
  exact h.choose_spec

/-- The fiber set `C(σ)`: marginals of permutation-invariant states supported in
`span 𝒱(purifOf σ)`. -/
noncomputable def Cset (k r : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    Set ((Fin k → Fin d) → (Fin k → Fin d) → ℂ) :=
  (fun X : Matrix (Fin k → Fin d × Fin d) (Fin k → Fin d × Fin d) ℂ =>
      (fun i j => ptraceSitesR X i j : (Fin k → Fin d) → (Fin k → Fin d) → ℂ)) ''
    {X | IsState X ∧ IsPermInvariant X ∧ SuppIn X (Submodule.span ℂ (almostSet k r (purifOf σ)))}

lemma isClosed_Cset (r : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) : IsClosed (Cset k r σ) := by
  apply IsCompact.isClosed
  apply (isCompact_Dset _).image
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [ptraceSitesR_apply]
  exact continuous_finset_sum _ (fun x _ => (continuous_apply _).comp (continuous_apply _))

lemma convex_Cset (r : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) : Convex ℝ (Cset k r σ) := by
  rintro _ ⟨X1, ⟨h1s, h1p, h1S⟩, rfl⟩ _ ⟨X2, ⟨h2s, h2p, h2S⟩, rfl⟩ a b ha hb hab
  refine ⟨(a : ℂ) • X1 + (b : ℂ) • X2, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (h1s.1.smul (Complex.zero_le_real.mpr ha)).add (h2s.1.smul (Complex.zero_le_real.mpr hb))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1s.2, h2s.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · intro π
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, h1p π, h2p π]
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (h1S (LinearMap.mem_range.mpr ⟨z, Matrix.toLin'_apply X1 z⟩))
    · exact Submodule.smul_mem _ _ (h2S (LinearMap.mem_range.mpr ⟨z, Matrix.toLin'_apply X2 z⟩))
  · funext i j
    simp only [ptraceSitesR_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, Finset.sum_add_distrib, Finset.mul_sum]

lemma Cset_almostIID (r : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ)
    (hσ : ∃ φ : Fin d × Fin d → ℂ, IsUnitVec φ ∧ ptraceR (proj φ) = σ)
    (Y : (Fin k → Fin d) → (Fin k → Fin d) → ℂ) (hY : Y ∈ Cset k r σ) :
    IsAlmostIID k r σ (Matrix.of Y) := by
  obtain ⟨X, ⟨hst, hperm, hsupp⟩, rfl⟩ := hY
  obtain ⟨hu, hp⟩ := purifOf_spec σ hσ
  exact ⟨d, purifOf σ, X, hu, hp, hst, rfl, hperm, hsupp⟩

lemma mem_Cset_of_almostIID (r : ℕ) (φ : Fin d × Fin d → ℂ) (hφ : IsUnitVec φ)
    (Xω : Matrix (Fin k → Fin d × Fin d) (Fin k → Fin d × Fin d) ℂ)
    (h : IsAlmostIID k r (proj φ) Xω) :
    (fun i j => ptraceSitesR Xω i j : (Fin k → Fin d) → (Fin k → Fin d) → ℂ) ∈
      Cset k r (ptraceR (proj φ)) := by
  obtain ⟨hst, hperm, hsupp⟩ := almostIID_pure_ref r φ hφ Xω h
  have hσ : ∃ φ' : Fin d × Fin d → ℂ, IsUnitVec φ' ∧ ptraceR (proj φ') = ptraceR (proj φ) :=
    ⟨φ, hφ, rfl⟩
  obtain ⟨_, hp'⟩ := purifOf_spec _ hσ
  obtain ⟨V, hV, hVφ⟩ := rotate_purif φ (purifOf (ptraceR (proj φ))) hp'.symm
  obtain ⟨h1, h2, h3, h4⟩ := rotate_ext V hV r φ Xω hst hperm hsupp
  refine ⟨rotT (k := k) (A := Fin d) V * Xω * (rotT V)ᴴ, ⟨h1, h2, ?_⟩, ?_⟩
  · rw [← hVφ]; exact h3
  · funext i j
    exact congrFun (congrFun h4 i) j

lemma ptraceSitesR_tpow {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) : ptraceSitesR (tpow k M) = tpow k (ptraceR M) := by
  ext i j
  simp only [ptraceSitesR_apply, tpow, Matrix.of_apply, ptraceR]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tpow_proj_eq {α : Type*} [Fintype α] [DecidableEq α] (φ : α → ℂ) :
    tpow k (proj φ) = proj (vtpow k φ) := by
  ext i j
  simp only [tpow, Matrix.of_apply, proj, vecMulVec_apply, vtpow, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]

lemma vtpow_unit {α : Type*} [Fintype α] [DecidableEq α] (φ : α → ℂ) (hφ : IsUnitVec φ) :
    IsUnitVec (vtpow k φ) := by
  unfold IsUnitVec at hφ ⊢
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α)) (fun _ a => ‖φ a‖ ^ 2)
  rw [Fintype.piFinset_univ] at h
  simp only [vtpow, norm_prod, ← Finset.prod_pow]
  rw [← h, hφ, Finset.prod_const_one]

lemma trace_proj_unit {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : IsUnitVec v) :
    (proj v).trace = 1 := by
  unfold IsUnitVec at hv
  simp only [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, Pi.star_apply]
  have : ∀ a, v a * star (v a) = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]

lemma vtpow_mem_almostSet {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) (φ : α → ℂ) :
    vtpow k φ ∈ almostSet k r φ := by
  refine ⟨1, vtpow (k - (k - r)) φ, ?_⟩
  funext i
  rw [permMat_mulVec_apply]
  simp only [phiTensorOmega, vkronSites, vtpow, Equiv.Perm.coe_one, Function.comp_id]
  rw [prod_split (Nat.sub_le k r)]
  rfl

lemma iid_almostIID (r : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsState σ) :
    IsAlmostIID k r σ (tpow k σ) := by
  obtain ⟨φ, hφ, hpur⟩ := exists_purif σ hσ
  refine ⟨d, φ, tpow k (proj φ), hφ, hpur, ⟨?_, ?_⟩, ?_, fun π => tpow_perm π _, ?_⟩
  · rw [tpow_proj_eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [tpow_proj_eq]; exact trace_proj_unit _ (vtpow_unit φ hφ)
  · rw [ptraceSitesR_tpow, hpur]
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.toLin'_apply, tpow_proj_eq]
    have : proj (vtpow k φ) *ᵥ z = (star (vtpow k φ) ⬝ᵥ z) • vtpow k φ := by
      funext i
      simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (vtpow_mem_almostSet r φ))

end Part1b




section Part1c

lemma marg_state {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] (φ : a × b → ℂ)
    (hφ : IsUnitVec φ) : IsState (ptraceR (proj φ)) := by
  have e : ptraceR (proj φ) = (Matrix.of fun i x => φ (i, x)) * (Matrix.of fun i x => φ (i, x))ᴴ := by
    ext i j; simp [ptraceR, proj, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
  refine ⟨?_, ?_⟩
  · rw [e]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · have h := trace_proj_unit φ hφ
    rw [← h]
    simp only [Matrix.trace, Matrix.diag, ptraceR, Matrix.of_apply]
    rw [Fintype.sum_prod_type]

lemma integral_apply2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ν : Measure Ω)
    (f : Ω → ι → ι → ℂ) (hf : Integrable f ν) (i j : ι) :
    (∫ x, f x ∂ν) i j = ∫ x, f x i j ∂ν := by
  rw [eval_integral (fun i => hf.eval i) i, eval_integral (fun j => (hf.eval i).eval j) j]

theorem part1 (d n k r : ℕ) (hd : 1 ≤ d) (hrk : r ≤ k) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ) :
    ∃ (μ : Measure (State (Fin d))) (ω : State (Fin d) → Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
        (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ σ : State (Fin d), IsAlmostIID k r σ.1 (ω σ)) ∧
        MatIntegrable μ ω ∧ ε ≤ expBound (d ^ 2) n k r ∧
        (matInt μ ω - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨Ψ, hΨu, hΨs, hΨm⟩ := exists_sym_purif ρ hρ hperm
  obtain ⟨⟨μ, ω, hμ, hω, hωint, hdom⟩, hbd⟩ :=
    theorem_4 (α := Fin d × Fin d) n k r hrk hkn Ψ hΨu hΨs
  haveI : IsProbabilityMeasure μ := hμ.1
  set ε := epsPure (Fintype.card (Fin d × Fin d)) n k r with hε
  have hcard : Fintype.card (Fin d × Fin d) = d ^ 2 := by simp [Fintype.card_prod, sq]
  have hdom' : (matInt μ (fun φ => ptraceSitesR (ω φ)) -
      ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
    have h1 := ptraceSitesR_psd hdom
    rw [ptraceSitesR_sub, ptraceSitesR_smul, ptraceSitesR_ptraceLast, hΨm,
      ← matInt_ptraceSitesR μ ω hωint] at h1
    exact h1
  -- normalization map
  set φ0 : Fin d × Fin d → ℂ := Pi.single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d)) 1 with hφ0
  have hφ0u : IsUnitVec φ0 := by
    unfold IsUnitVec
    rw [Finset.sum_eq_single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d))]
    · simp [φ0]
    · intro b _ hb; simp [φ0, Pi.single_apply, hb]
    · simp
  have hUc : Continuous (fun φ : Fin d × Fin d → ℂ => ∑ a, ‖φ a‖ ^ 2) :=
    continuous_finset_sum _ (fun a _ => ((continuous_apply a).norm).pow 2)
  have hUm : MeasurableSet {φ : Fin d × Fin d → ℂ | IsUnitVec φ} :=
    measurableSet_eq_fun hUc.measurable measurable_const
  classical
  set nrm : (Fin d × Fin d → ℂ) → (Fin d × Fin d → ℂ) := fun φ => if IsUnitVec φ then φ else φ0
    with hnrm
  have hnrm_u : ∀ φ, IsUnitVec (nrm φ) := by
    intro φ; by_cases h : IsUnitVec φ
    · simp only [nrm, if_pos h]; exact h
    · simp only [nrm, if_neg h]; exact hφ0u
  have hnrm_m : Measurable nrm := Measurable.ite hUm measurable_id measurable_const
  have hentry : ∀ a b : Fin d, Continuous (fun ψ : Fin d × Fin d → ℂ => ptraceR (proj ψ) a b) := by
    intro a b
    simp only [ptraceR, proj, vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
    exact continuous_finset_sum _ (fun x _ => (continuous_apply _).mul (continuous_apply _).star)
  set F : (Fin d × Fin d → ℂ) → State (Fin d) :=
    fun φ => ⟨ptraceR (proj (nrm φ)), marg_state (nrm φ) (hnrm_u φ)⟩ with hF
  have hFm : Measurable F := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    exact (hentry a b).measurable.comp hnrm_m
  set f1 : (Fin d × Fin d → ℂ) → (Fin d → Fin d → ℂ) := fun φ a b => ptraceR (proj φ) a b with hf1
  have hf1m : Measurable f1 := by
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    exact (hentry a b).measurable
  set π : State (Fin d) → (Fin d → Fin d → ℂ) := fun σ a b => σ.1 a b with hπ
  have hπm : Measurable π := by
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    have hval : Measurable (fun σ : State (Fin d) => (σ.1 : Fin d → Fin d → ℂ)) := measurable_subtype_coe
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hval)
  have hFπ : ∀ᵐ φ ∂μ, π (F φ) = f1 φ := by
    filter_upwards [hμ.2] with φ hφ
    simp only [π, F, f1, nrm, if_pos hφ]
  -- the family to average
  set g : (Fin d × Fin d → ℂ) → (Fin k → Fin d) → (Fin k → Fin d) → ℂ :=
    fun φ i j => ptraceSitesR (ω φ) i j with hg
  have hgint : Integrable g μ := by
    apply Integrable.of_eval; intro i
    apply Integrable.of_eval; intro j
    exact matIntegrable_ptraceSitesR μ ω hωint i j
  have hgC : ∀ᵐ φ ∂μ, g φ ∈ Cset k r (Matrix.of (f1 φ)) := by
    filter_upwards [hμ.2] with φ hφ
    exact mem_Cset_of_almostIID r φ hφ (ω φ) (hω φ hφ)
  have hgb : ∀ᵐ φ ∂μ, ‖g φ‖ ≤ 1 := by
    filter_upwards [hμ.2] with φ hφ
    apply state_norm_le
    exact ptraceSitesR_state (almostIID_pure_ref r φ hφ (ω φ) (hω φ hφ)).1
  obtain ⟨ω', hω'C, hω'int, hω'eq⟩ := fiber_average μ f1 hf1m F hFm π hπm hFπ
    (fun x => Cset k r (Matrix.of x)) (fun x => convex_Cset r _) (fun x => isClosed_Cset r _)
    g hgint.aestronglyMeasurable hgC hgb (fun σ i j => tpow k σ.1 i j)
  refine ⟨μ.map F, fun σ => Matrix.of (ω' σ), ε, Measure.isProbabilityMeasure_map hFm.aemeasurable,
    ?_, ?_, ?_, ?_⟩
  · intro σ
    rcases hω'C σ with h | h
    · exact Cset_almostIID r σ.1 (exists_purif σ.1 σ.2) (ω' σ) h
    · show IsAlmostIID k r σ.1 (Matrix.of (ω' σ))
      rw [h]; exact iid_almostIID r σ.1 σ.2
  · intro i j
    exact (hω'int.eval i).eval j
  · rw [← hcard]; exact hbd
  · have hmat : matInt (μ.map F) (fun σ => Matrix.of (ω' σ)) =
        matInt μ (fun φ => ptraceSitesR (ω φ)) := by
      ext i j
      simp only [matInt, Matrix.of_apply]
      rw [← integral_apply2 _ ω' hω'int i j, hω'eq, integral_apply2 _ g hgint i j]
    rw [hmat]
    exact hdom'

end Part1c




section HaarAux

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable instance instBorelMatrix : BorelSpace (Matrix α α ℂ) :=
  inferInstanceAs (BorelSpace (α → α → ℂ))

lemma unitary_entry_le (U : Matrix.unitaryGroup α ℂ) (i j : α) : ‖(U : Matrix α α ℂ) i j‖ ≤ 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have h2 : ∑ x, ‖(U : Matrix α α ℂ) x j‖ ^ 2 = 1 := by
    have : ∀ x, star ((U : Matrix α α ℂ) x j) * (U : Matrix α α ℂ) x j = ((‖(U : Matrix α α ℂ) x j‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [this] at h
    exact_mod_cast h
  have h3 : ‖(U : Matrix α α ℂ) i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖(U : Matrix α α ℂ) x j‖ ^ 2) (fun x _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : Matrix α α ℂ) i j)]

instance instCompactUnitary : CompactSpace (Matrix.unitaryGroup α ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hK : IsCompact ((Set.pi Set.univ (fun _ : α => Set.pi Set.univ (fun _ : α => Metric.closedBall (0 : ℂ) 1))) :
      Set (Matrix α α ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 1))
  apply hK.of_isClosed_subset (isClosed_unitary (R := Matrix α α ℂ))
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_true_left]
  intro i j
  exact unitary_entry_le ⟨U, hU⟩ i j

noncomputable def haarU : Measure (Matrix.unitaryGroup α ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup α ℂ))

lemma haarU_isHaar : IsHaarUnitary (haarU (α := α)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · unfold haarU
    have := Measure.haarMeasure_self (G := Matrix.unitaryGroup α ℂ) (K₀ := ⊤)
    simpa using this
  · intro V s hs
    unfold haarU
    rw [← Measure.map_apply (measurable_const_mul V) hs, map_mul_left_eq_self]

lemma unitary_col_unit (U : Matrix.unitaryGroup α ℂ) (j : α) :
    IsUnitVec (fun a => (U : Matrix α α ℂ) a j) := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∀ x, star ((U : Matrix α α ℂ) x j) * (U : Matrix α α ℂ) x j = ((‖(U : Matrix α α ℂ) x j‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [this] at h
  unfold IsUnitVec
  exact_mod_cast h

noncomputable def unifPure [Nonempty α] : Measure (α → ℂ) :=
  (haarU (α := α)).map (fun U : Matrix.unitaryGroup α ℂ => (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1)

lemma cont_f [Nonempty α] : Continuous (fun U : Matrix.unitaryGroup α ℂ =>
    (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) (1 : ℂ)) := by
  apply continuous_pi; intro a
  simp only [mulVec, dotProduct]
  apply continuous_finset_sum; intro b _
  apply Continuous.mul _ continuous_const
  exact continuous_subtype_val.matrix_elem a b

lemma unifPure_isUniform [Nonempty α] : IsUniformPure (unifPure (α := α)) := by
  have hH := haarU_isHaar (α := α)
  haveI := hH.1
  have hf := cont_f (α := α)
  refine ⟨?_, ?_, ?_⟩
  · unfold unifPure
    exact Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  · unfold unifPure
    have hmeas : MeasurableSet {v : α → ℂ | IsUnitVec v} := by
      unfold IsUnitVec
      apply measurableSet_eq_fun _ measurable_const
      apply Finset.measurable_sum; intro a _
      exact ((continuous_apply a).norm.pow 2).measurable
    rw [ae_map_iff hf.measurable.aemeasurable hmeas]
    apply Filter.Eventually.of_forall
    intro U
    have h1 : (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1 =
        fun a => (U : Matrix α α ℂ) a (Classical.arbitrary α) := by
      funext a; simp [mulVec, dotProduct, Pi.single_apply]
    show IsUnitVec ((U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1)
    rw [h1]; exact unitary_col_unit U _
  · intro U s hs
    unfold unifPure
    have hU : Measurable (fun v : α → ℂ => (U : Matrix α α ℂ) *ᵥ v) := by
      apply Continuous.measurable
      apply continuous_pi; intro a
      simp only [mulVec, dotProduct]
      exact continuous_finset_sum _ (fun b _ => continuous_const.mul (continuous_apply b))
    rw [Measure.map_apply hf.measurable (hU hs), Measure.map_apply hf.measurable hs]
    have : (fun V : Matrix.unitaryGroup α ℂ => (V : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1) ⁻¹'
        ((fun v => (U : Matrix α α ℂ) *ᵥ v) ⁻¹' s) =
        (fun V => U * V) ⁻¹' ((fun V : Matrix.unitaryGroup α ℂ => (V : Matrix α α ℂ) *ᵥ
          Pi.single (Classical.arbitrary α) 1) ⁻¹' s) := by
      ext V
      simp only [Set.mem_preimage, Matrix.UnitaryGroup.mul_apply, Matrix.mulVec_mulVec]
    rw [this, hH.2 U _ (hf.measurable hs)]

end HaarAux




section Part2

lemma min_le_expBound (D n k : ℕ) (hD : 1 ≤ D) (hkn : k ≤ n) :
    min ((D : ℝ) * k / n) 1 ≤ expBound D n k 0 := by
  have hnn : 0 ≤ expBound D n k 0 := by unfold expBound; positivity
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact le_trans (min_le_left _ _) hnn
  rcases Nat.eq_or_lt_of_le hkn with hkn' | hkn'
  · subst hkn'
    apply le_trans (min_le_right _ _)
    unfold expBound
    simp
  -- 1 ≤ k < n
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : 1 ≤ n - k := by omega
  have hmR : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold expBound
  simp only [Nat.cast_zero, zero_add, mul_one]
  rcases Nat.eq_or_lt_of_le hD with hD1 | hD2
  · -- D = 1
    subst hD1
    apply le_trans (min_le_left _ _)
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
    have h := Real.add_one_le_exp ((k : ℝ) / n - 1)
    have e : -(((n - k : ℕ) : ℝ) / n) = (k : ℝ) / n - 1 := by
      rw [hmR]; field_simp; ring
    rw [e]; linarith
  · -- D ≥ 2
    apply le_trans (min_le_right _ _)
    have hbase : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - k + 1 := by omega
      exact_mod_cast this
    have h1 : ((n - k + 1 : ℕ) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) ^ (D - 1) :=
      le_self_pow₀ hbase (by omega)
    have h2 : 1 - ((n - k : ℕ) : ℝ) / n ≤ Real.exp (-(((n - k : ℕ) : ℝ) / n)) := by
      have := Real.add_one_le_exp (-(((n - k : ℕ) : ℝ) / n)); linarith
    have h3 : 1 ≤ ((n - k + 1 : ℕ) : ℝ) * (1 - ((n - k : ℕ) : ℝ) / n) := by
      have e1 : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by push_cast [hmR]; ring
      rw [e1, hmR]
      have e2 : ((n : ℝ) - k + 1) * (1 - ((n : ℝ) - k) / n) = ((n : ℝ) - k + 1) * k / n := by
        field_simp; ring
      rw [e2, le_div_iff₀ hn]
      nlinarith
    have h4 : 0 ≤ 1 - ((n - k : ℕ) : ℝ) / n := by
      rw [hmR, sub_nonneg, div_le_one hn]; linarith
    have h5 : 0 ≤ Real.exp (-(((n - k : ℕ) : ℝ) / n)) := (Real.exp_pos _).le
    calc (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) * (1 - ((n - k : ℕ) : ℝ) / n) := h3
      _ ≤ ((n - k + 1 : ℕ) : ℝ) * Real.exp (-(((n - k : ℕ) : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ ((n - k + 1 : ℕ) : ℝ) ^ (D - 1) * Real.exp (-(((n - k : ℕ) : ℝ) / n)) :=
          mul_le_mul_of_nonneg_right h1 h5

lemma tpow_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {X : Matrix ι ι ℂ}
    (hX : IsState X) (i j : Fin k → ι) : ‖tpow k X i j‖ ≤ 1 := by
  simp only [tpow, Matrix.of_apply, norm_prod]
  exact Finset.prod_le_one (fun t _ => norm_nonneg _) (fun t _ => state_entry_le hX _ _)

lemma measurable_state_entry {d : ℕ} (a b : Fin d) :
    Measurable (fun σ : State (Fin d) => σ.1 a b) := by
  have hval : Measurable (fun σ : State (Fin d) => (σ.1 : Fin d → Fin d → ℂ)) := measurable_subtype_coe
  exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hval)

lemma matIntegrable_tpow_state {d k : ℕ} (μ : Measure (State (Fin d))) [IsProbabilityMeasure μ] :
    MatIntegrable μ (fun σ => tpow k σ.1) := by
  intro i j
  apply Integrable.of_bound _ 1 (Filter.Eventually.of_forall (fun σ => tpow_entry_le σ.2 i j))
  apply Measurable.aestronglyMeasurable
  simp only [tpow, Matrix.of_apply]
  exact Finset.measurable_prod _ (fun t _ => measurable_state_entry _ _)

lemma aesm_tpow_state {d k : ℕ} (μ : Measure (State (Fin d))) (i j : Fin k → Fin d) :
    AEStronglyMeasurable (fun σ : State (Fin d) => tpow k σ.1 i j) μ := by
  apply Measurable.aestronglyMeasurable
  simp only [tpow, Matrix.of_apply]
  exact Finset.measurable_prod _ (fun t _ => measurable_state_entry _ _)

/-- The pushforward of a pure-state measure on `Fin d × Fin d` to states on `Fin d` by the
partial trace (non-unit vectors are sent to a fixed state). -/
lemma exists_marg_map (d : ℕ) (hd : 1 ≤ d) :
    ∃ F : (Fin d × Fin d → ℂ) → State (Fin d), Measurable F ∧
      ∀ φ, IsUnitVec φ → (F φ).1 = ptraceR (proj φ) := by
  classical
  set φ0 : Fin d × Fin d → ℂ := Pi.single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d)) 1 with hφ0
  have hφ0u : IsUnitVec φ0 := by
    unfold IsUnitVec
    rw [Finset.sum_eq_single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d))]
    · simp [φ0]
    · intro b _ hb; simp [φ0, Pi.single_apply, hb]
    · simp
  have hUc : Continuous (fun φ : Fin d × Fin d → ℂ => ∑ a, ‖φ a‖ ^ 2) :=
    continuous_finset_sum _ (fun a _ => ((continuous_apply a).norm).pow 2)
  have hUm : MeasurableSet {φ : Fin d × Fin d → ℂ | IsUnitVec φ} :=
    measurableSet_eq_fun hUc.measurable measurable_const
  set nrm : (Fin d × Fin d → ℂ) → (Fin d × Fin d → ℂ) := fun φ => if IsUnitVec φ then φ else φ0
  have hnrm_u : ∀ φ, IsUnitVec (nrm φ) := by
    intro φ; by_cases h : IsUnitVec φ
    · simp only [nrm, if_pos h]; exact h
    · simp only [nrm, if_neg h]; exact hφ0u
  have hnrm_m : Measurable nrm := Measurable.ite hUm measurable_id measurable_const
  have hentry : ∀ a b : Fin d, Continuous (fun ψ : Fin d × Fin d → ℂ => ptraceR (proj ψ) a b) := by
    intro a b
    simp only [ptraceR, proj, vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
    exact continuous_finset_sum _ (fun x _ => (continuous_apply _).mul (continuous_apply _).star)
  refine ⟨fun φ => ⟨ptraceR (proj (nrm φ)), marg_state (nrm φ) (hnrm_u φ)⟩, ?_, ?_⟩
  · apply Measurable.subtype_mk
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    exact (hentry a b).measurable.comp hnrm_m
  · intro φ hφ
    simp only [nrm, if_pos hφ]

theorem part2 (d n k : ℕ) (hd : 1 ≤ d) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ) :
    ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ MatIntegrable μ (fun σ => tpow k σ.1) ∧
        ε ≤ ((d : ℝ) ^ 2 * k) / n ∧ ε ≤ expBound (d ^ 2) n k 0 ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨Ψ, hΨu, hΨs, hΨm⟩ := exists_sym_purif ρ hρ hperm
  obtain ⟨hpm, hint, hdom⟩ := corollary_1 (α := Fin d × Fin d) n k hkn Ψ hΨu hΨs
    (unifPure (α := Fin d × Fin d)) (unifPure_isUniform (α := Fin d × Fin d))
  set μc := corMeasure (unifPure (α := Fin d × Fin d)) n (proj Ψ) with hμc
  haveI : IsProbabilityMeasure μc := hpm.1
  obtain ⟨F, hFm, hFv⟩ := exists_marg_map d hd
  have hcard : ((Fintype.card (Fin d × Fin d) : ℕ) : ℝ) = (d : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hpull : matInt (μc.map F) (fun σ => tpow k σ.1) =
      ptraceSitesR (matInt μc (fun φ => tpow k (proj φ))) := by
    rw [matInt_map μc F hFm.aemeasurable _ (fun i j => aesm_tpow_state _ i j),
      ← matInt_ptraceSitesR μc _ hint]
    ext i j
    simp only [matInt, Matrix.of_apply]
    apply integral_congr_ae
    filter_upwards [hpm.2] with φ hφ
    rw [hFv φ hφ, ptraceSitesR_tpow]
  have hdom' : (ptraceSitesR (matInt μc (fun φ => tpow k (proj φ))) -
      ((1 - (d : ℝ) ^ 2 * k / n : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
    have h1 := ptraceSitesR_psd hdom
    rw [ptraceSitesR_sub, ptraceSitesR_smul, ptraceSitesR_ptraceLast, hΨm, hcard] at h1
    exact h1
  have hpsd : (ptraceSitesR (matInt μc (fun φ => tpow k (proj φ)))).PosSemidef := by
    apply ptraceSitesR_psd
    apply matInt_psd μc _ (Filter.Eventually.of_forall (fun φ => ?_)) hint
    rw [tpow_proj_eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  haveI hPF : IsProbabilityMeasure (μc.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
  refine ⟨μc.map F, min ((d : ℝ) ^ 2 * k / n) 1, hPF,
    matIntegrable_tpow_state _, min_le_left _ _, ?_, ?_⟩
  · have := min_le_expBound (d ^ 2) n k (Nat.one_le_pow _ _ (by omega)) hkn
    push_cast at this
    exact this
  · rw [hpull]
    by_cases hD : (d : ℝ) ^ 2 * k / n ≤ 1
    · rw [min_eq_left hD]; exact hdom'
    · rw [min_eq_right (le_of_not_ge hD), sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
      exact hpsd

end Part2




section Part34

/-- Push a pure-state measure to states through a continuous state-valued map. -/
lemma exists_state_map {β : Type*} [Fintype β] [DecidableEq β] {d : ℕ} (φ0 : β → ℂ)
    (hφ0u : IsUnitVec φ0) (G : (β → ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (hGc : ∀ a b, Continuous (fun φ => G φ a b)) (hGs : ∀ φ, IsUnitVec φ → IsState (G φ)) :
    ∃ F : (β → ℂ) → State (Fin d), Measurable F ∧ (∀ φ, IsUnitVec φ → (F φ).1 = G φ) ∧
      ∀ φ, ∃ ψ, IsUnitVec ψ ∧ (F φ).1 = G ψ := by
  classical
  have hUc : Continuous (fun φ : β → ℂ => ∑ a, ‖φ a‖ ^ 2) :=
    continuous_finset_sum _ (fun a _ => ((continuous_apply a).norm).pow 2)
  have hUm : MeasurableSet {φ : β → ℂ | IsUnitVec φ} :=
    measurableSet_eq_fun hUc.measurable measurable_const
  set nrm : (β → ℂ) → (β → ℂ) := fun φ => if IsUnitVec φ then φ else φ0 with hnrm
  have hnrm_u : ∀ φ, IsUnitVec (nrm φ) := by
    intro φ; by_cases h : IsUnitVec φ
    · simp only [nrm, if_pos h]; exact h
    · simp only [nrm, if_neg h]; exact hφ0u
  have hnrm_m : Measurable nrm := Measurable.ite hUm measurable_id measurable_const
  refine ⟨fun φ => ⟨G (nrm φ), hGs _ (hnrm_u φ)⟩, ?_, ?_, ?_⟩
  · apply Measurable.subtype_mk
    apply measurable_pi_lambda; intro a
    apply measurable_pi_lambda; intro b
    exact (hGc a b).measurable.comp hnrm_m
  · intro φ hφ
    simp only [nrm, if_pos hφ]
  · intro φ
    exact ⟨nrm φ, hnrm_u φ, rfl⟩

lemma unit_single {β : Type*} [Fintype β] [DecidableEq β] (b0 : β) :
    IsUnitVec (Pi.single b0 1 : β → ℂ) := by
  unfold IsUnitVec
  rw [Finset.sum_eq_single b0]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

lemma proj_state {β : Type*} [Fintype β] [DecidableEq β] (φ : β → ℂ) (hφ : IsUnitVec φ) :
    IsState (proj φ) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star φ, trace_proj_unit φ hφ⟩

lemma cont_proj_entry {β : Type*} [Fintype β] (a b : β) :
    Continuous (fun φ : β → ℂ => proj φ a b) := by
  simp only [proj, vecMulVec_apply, Pi.star_apply]
  exact (continuous_apply _).mul (continuous_apply _).star

/-- Dephasing: keep the diagonal. -/
noncomputable def deph {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => M i i)

lemma deph_psd {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (deph M).PosSemidef := by
  unfold deph
  rw [Matrix.posSemidef_diagonal_iff]
  intro i; exact hM.diag_nonneg

lemma deph_sub_smul {I : Type*} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) (c : ℂ) :
    deph (A - c • B) = deph A - c • deph B := by
  ext i j
  simp only [deph, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma deph_matInt {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] (μ : Measure Ω)
    (F : Ω → Matrix I I ℂ) : deph (matInt μ F) = matInt μ (fun x => deph (F x)) := by
  ext i j
  simp only [deph, matInt, Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs with h
  · subst h; rfl
  · simp

lemma deph_tpow {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} (X : Matrix β β ℂ) :
    deph (tpow k X) = tpow k (deph X) := by
  ext i j
  simp only [deph, tpow, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm

lemma deph_state {β : Type*} [Fintype β] [DecidableEq β] {X : Matrix β β ℂ} (hX : IsState X) :
    IsState (deph X) := by
  refine ⟨deph_psd hX.1, ?_⟩
  rw [← hX.2]
  simp [deph, Matrix.trace, Matrix.diag]

lemma measurableSet_diagStates (d : ℕ) :
    MeasurableSet {σ : State (Fin d) | ∀ a b, a ≠ b → σ.1 a b = 0} := by
  have : {σ : State (Fin d) | ∀ a b, a ≠ b → σ.1 a b = 0} =
      ⋂ a : Fin d, ⋂ b : Fin d, {σ | a ≠ b → σ.1 a b = 0} := by
    ext σ; simp
  rw [this]
  apply MeasurableSet.iInter; intro a
  apply MeasurableSet.iInter; intro b
  by_cases h : a = b
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_implies]
    exact measurable_state_entry a b (measurableSet_singleton 0)

theorem part3 (d n k : ℕ) (hd : 1 ≤ d) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ)
    (hdiag : ∀ x y, x ≠ y → ρ x y = 0) :
    ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∀ a b, a ≠ b → σ.1 a b = 0) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hre : ∀ x, 0 ≤ (ρ x x).re := fun x => (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := x))).1
  have him : ∀ x, (ρ x x).im = 0 := fun x => ((Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := x))).2).symm
  have hρx : ∀ x, ρ x x = (((ρ x x).re : ℝ) : ℂ) := fun x => Complex.ext rfl (by simp [him x])
  set Ψ : (Fin n → Fin d) → ℂ := fun x => ((Real.sqrt (ρ x x).re : ℝ) : ℂ) with hΨ
  have hΨu : IsUnitVec Ψ := by
    unfold IsUnitVec
    have h1 : ∀ x, ‖Ψ x‖ ^ 2 = (ρ x x).re := by
      intro x
      simp only [Ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (hre x)
    simp_rw [h1]
    have := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Complex.re_sum] using this
  have hΨs : IsSymVec Ψ := by
    intro π; funext x
    rw [permMat_mulVec_apply]
    have := congrFun (congrFun (hperm π) x) x
    rw [permMat_conj_apply] at this
    simp only [Ψ, this]
  obtain ⟨hpm, hint, hdom⟩ := corollary_1 (α := Fin d) n k hkn Ψ hΨu hΨs
    (unifPure (α := Fin d)) (unifPure_isUniform (α := Fin d))
  set μc := corMeasure (unifPure (α := Fin d)) n (proj Ψ) with hμc
  haveI : IsProbabilityMeasure μc := hpm.1
  obtain ⟨F, hFm, hFv, hFall⟩ := exists_state_map (Pi.single (⟨0, hd⟩ : Fin d) 1)
    (unit_single _) (fun φ => deph (proj φ))
    (fun a b => by
      simp only [deph, Matrix.diagonal_apply]
      split_ifs
      · exact cont_proj_entry _ _
      · exact continuous_const)
    (fun φ hφ => deph_state (proj_state φ hφ))
  haveI hPF : IsProbabilityMeasure (μc.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
  have hptr : deph (ptraceLast hkn (proj Ψ)) = ptraceLast hkn ρ := by
    ext i j
    simp only [deph, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      rw [ptraceLast_apply', ptraceLast_apply']
      apply Finset.sum_congr rfl; intro y _
      simp only [proj, vecMulVec_apply, Pi.star_apply, Ψ, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hre _), ← hρx]
    · rw [ptraceLast_apply']
      symm
      apply Finset.sum_eq_zero; intro y _
      apply hdiag
      intro he
      apply h
      have := congrArg (fun z => (siteSplit (Fin d) k n hkn z).1) he
      simpa using this
  have hpull : matInt (μc.map F) (fun σ => tpow k σ.1) =
      deph (matInt μc (fun φ => tpow k (proj φ))) := by
    rw [matInt_map μc F hFm.aemeasurable _ (fun i j => aesm_tpow_state _ i j), deph_matInt]
    ext i j
    simp only [matInt, Matrix.of_apply]
    apply integral_congr_ae
    filter_upwards [hpm.2] with φ hφ
    rw [hFv φ hφ, deph_tpow]
  refine ⟨μc.map F, (d : ℝ) * k / n, hPF, ?_, matIntegrable_tpow_state _, le_refl _, ?_⟩
  · rw [ae_map_iff hFm.aemeasurable (measurableSet_diagStates d)]
    apply Filter.Eventually.of_forall
    intro φ
    obtain ⟨ψ, _, hψ⟩ := hFall φ
    intro a b hab
    show (F φ).1 a b = 0
    rw [hψ]
    simp [deph, Matrix.diagonal_apply, hab]
  · rw [hpull]
    have h1 := deph_psd hdom
    rw [deph_sub_smul, hptr] at h1
    simpa [Fintype.card_fin] using h1

end Part34




section Part4

lemma permMat_mul_mulVec {γ : Type*} [Fintype γ] [DecidableEq γ] {n : ℕ} (g h : Equiv.Perm (Fin n))
    (v : (Fin n → γ) → ℂ) : permMat (g * h) *ᵥ v = permMat g *ᵥ (permMat h *ᵥ v) := by
  funext x
  rw [permMat_mulVec_apply, permMat_mulVec_apply, permMat_mulVec_apply]
  rfl

lemma proj_mulVec' {β : Type*} [Fintype β] (ψ u : β → ℂ) : proj ψ *ᵥ u = (star ψ ⬝ᵥ u) • ψ := by
  funext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring

/-- A permutation-invariant pure state on `n > d` sites is symmetric. -/
lemma sym_of_pure_permInv {d n : ℕ} (hdn : d < n) (ψ : (Fin n → Fin d) → ℂ) (hψ : IsUnitVec ψ)
    (hperm : IsPermInvariant (proj ψ)) : IsSymVec ψ := by
  set c : Equiv.Perm (Fin n) → ℂ := fun π => star ψ ⬝ᵥ (permMat π *ᵥ ψ) with hc
  have hψψ : star ψ ⬝ᵥ ψ = 1 := star_dot_self ψ hψ
  have hψ0 : ψ ≠ 0 := by intro h; rw [h] at hψψ; simp at hψψ
  have hcv : ∀ π, permMat π *ᵥ ψ = c π • ψ := by
    intro π
    have h1 : proj ψ *ᵥ (permMat π *ᵥ ψ) = permMat π *ᵥ ψ := by
      calc proj ψ *ᵥ (permMat π *ᵥ ψ)
          = (permMat π * proj ψ * (permMat π)ᴴ) *ᵥ (permMat π *ᵥ ψ) := by rw [hperm π]
        _ = permMat π *ᵥ (proj ψ *ᵥ (((permMat π)ᴴ * permMat π) *ᵥ ψ)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = permMat π *ᵥ ψ := by
            rw [permMat_conjTranspose_mul, Matrix.one_mulVec, proj_mulVec', hψψ, one_smul]
    rw [← h1, proj_mulVec']
  have hsmul_inj : ∀ a b : ℂ, a • ψ = b • ψ → a = b := by
    intro a b h
    have := congrArg (fun v => star ψ ⬝ᵥ v) h
    simp only [dotProduct_smul, hψψ, smul_eq_mul, mul_one] at this
    exact this
  have hmul : ∀ g h, c (g * h) = c g * c h := by
    intro g h
    apply hsmul_inj
    rw [← hcv, permMat_mul_mulVec, hcv h, Matrix.mulVec_smul, hcv g, smul_smul, mul_comm]
  have hone : c 1 = 1 := by
    apply hsmul_inj
    rw [← hcv, one_smul]; funext x; rw [permMat_mulVec_apply]; rfl
  obtain ⟨x0, hx0⟩ : ∃ x0, ψ x0 ≠ 0 := by
    by_contra h; push Not at h; exact hψ0 (funext h)
  obtain ⟨i, j, hij, hx⟩ := Fintype.exists_ne_map_eq_of_card_lt x0 (by simp [hdn])
  have hτ0 : c (Equiv.swap i j) = 1 := by
    have h1 := congrFun (hcv (Equiv.swap i j)) x0
    rw [permMat_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hfix : x0 ∘ ⇑(Equiv.swap i j) = x0 := by
      funext t
      simp only [Function.comp, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hx]
      · rw [h2, hx]
      · rfl
    rw [hfix] at h1
    have h2 : (c (Equiv.swap i j) - 1) * ψ x0 = 0 := by rw [sub_mul, ← h1]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx0
  have hswap : ∀ a b, a ≠ b → c (Equiv.swap a b) = 1 := by
    intro a b hab
    obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hij hab)
    rw [← hg, hmul, hmul, hτ0, mul_one, ← hmul, mul_inv_cancel, hone]
  have hall : ∀ π, c π = 1 := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact hone
    | swap_mul f x y hxy ih => rw [hmul, hswap x y hxy, ih, one_mul]
  intro π
  rw [hcv π, hall π, one_smul]

lemma trace_ptraceLast {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) : (ptraceLast hkn M).trace = M.trace := by
  unfold ptraceLast
  have h1 : ∀ N : Matrix ((Fin k → α) × (Fin (n - k) → α)) ((Fin k → α) × (Fin (n - k) → α)) ℂ,
      (ptraceR N).trace = N.trace := by
    intro N; simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]
  rw [h1]
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp (siteSplit α k n hkn).symm (fun p => M p p)

lemma measurableSet_pureStates (d : ℕ) :
    MeasurableSet {σ : State (Fin d) | ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v} := by
  have hUc : Continuous (fun φ : Fin d → ℂ => ∑ a, ‖φ a‖ ^ 2) :=
    continuous_finset_sum _ (fun a _ => ((continuous_apply a).norm).pow 2)
  have hK : IsCompact {v : Fin d → ℂ | IsUnitVec v} := by
    apply (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset
      (isClosed_eq hUc continuous_const)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have h1 : ‖v a‖ ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun b => ‖v b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ a)
    nlinarith [norm_nonneg (v a)]
  have hpc : Continuous (fun v : Fin d → ℂ => proj v) := by
    apply continuous_pi; intro a; apply continuous_pi; intro b
    exact cont_proj_entry a b
  have hcl : IsClosed ((fun v : Fin d → ℂ => proj v) '' {v | IsUnitVec v}) :=
    (hK.image hpc).isClosed
  have e : {σ : State (Fin d) | ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v} =
      Subtype.val ⁻¹' ((fun v : Fin d → ℂ => proj v) '' {v | IsUnitVec v}) := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨v, hv, h⟩; exact ⟨v, hv, h.symm⟩
    · rintro ⟨v, hv, h⟩; exact ⟨v, hv, h.symm⟩
  rw [e]
  exact measurable_subtype_coe hcl.measurableSet

theorem part4 (d n k : ℕ) (hd : 1 ≤ d) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ)
    (hpure : ∃ ψ : (Fin n → Fin d) → ℂ, IsUnitVec ψ ∧ ρ = proj ψ) :
    ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨ψ, hψu, rfl⟩ := hpure
  obtain ⟨F, hFm, hFv, hFall⟩ := exists_state_map (Pi.single (⟨0, hd⟩ : Fin d) 1)
    (unit_single _) (fun φ => proj φ) (fun a b => cont_proj_entry a b)
    (fun φ hφ => proj_state φ hφ)
  have hpureF : ∀ ν : Measure (Fin d → ℂ),
      ∀ᵐ σ ∂(ν.map F), ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v := by
    intro ν
    rw [ae_map_iff hFm.aemeasurable (measurableSet_pureStates d)]
    exact Filter.Eventually.of_forall (fun φ => hFall φ)
  have hpullF : ∀ ν : Measure (Fin d → ℂ), (∀ᵐ φ ∂ν, IsUnitVec φ) →
      matInt (ν.map F) (fun σ => tpow k σ.1) = matInt ν (fun φ => tpow k (proj φ)) := by
    intro ν hν
    rw [matInt_map ν F hFm.aemeasurable _ (fun i j => aesm_tpow_state _ i j)]
    ext i j
    simp only [matInt, Matrix.of_apply]
    apply integral_congr_ae
    filter_upwards [hν] with φ hφ
    rw [hFv φ hφ]
  have hU := unifPure_isUniform (α := Fin d)
  haveI : IsProbabilityMeasure (unifPure (α := Fin d)) := hU.1
  by_cases hcase : 1 ≤ k ∧ (d : ℝ) * k / n < 1
  · -- symmetric case
    obtain ⟨hk1, hlt⟩ := hcase
    have hn : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdn : d < n := by
      have h1 : (d : ℝ) * k < n := by rwa [div_lt_one hnR] at hlt
      have h2 : (d : ℝ) ≤ d * k := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      exact_mod_cast (lt_of_le_of_lt h2 h1)
    have hsym := sym_of_pure_permInv hdn ψ hψu hperm
    obtain ⟨hpm, hint, hdom⟩ := corollary_1 (α := Fin d) n k hkn ψ hψu hsym
      (unifPure (α := Fin d)) hU
    set μc := corMeasure (unifPure (α := Fin d)) n (proj ψ) with hμc
    haveI : IsProbabilityMeasure μc := hpm.1
    haveI hPF : IsProbabilityMeasure (μc.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
    refine ⟨μc.map F, (d : ℝ) * k / n, hPF, hpureF μc, matIntegrable_tpow_state _, le_refl _, ?_⟩
    rw [hpullF μc hpm.2]
    simpa [Fintype.card_fin] using hdom
  · -- trivial cases
    set μp := unifPure (α := Fin d) with hμp
    haveI hPF : IsProbabilityMeasure (μp.map F) := Measure.isProbabilityMeasure_map hFm.aemeasurable
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      refine ⟨μp.map F, 0, hPF, hpureF μp, matIntegrable_tpow_state _, by simp, ?_⟩
      have h0 : matInt (μp.map F) (fun σ => tpow 0 σ.1) - (((1 : ℝ) - 0 : ℝ) : ℂ) •
          ptraceLast hkn (proj ψ) = 0 := by
        ext i j
        have hij : i = j := Subsingleton.elim _ _
        subst hij
        have h1 : ptraceLast hkn (proj ψ) i i = 1 := by
          have := trace_ptraceLast hkn (proj ψ)
          rw [trace_proj_unit ψ hψu] at this
          rw [← this, Matrix.trace,
            Finset.sum_eq_single i (fun b _ hb => absurd (Subsingleton.elim b i) hb)
              (fun h => absurd (Finset.mem_univ i) h)]
          rfl
        simp only [Matrix.sub_apply, Matrix.smul_apply, h1, matInt, Matrix.of_apply, tpow,
          Finset.univ_eq_empty, Finset.prod_empty]
        simp
      rw [h0]; exact Matrix.PosSemidef.zero
    · have hge : 1 ≤ (d : ℝ) * k / n := by
        by_contra h; exact hcase ⟨hk1, lt_of_not_ge h⟩
      refine ⟨μp.map F, 1, hPF, hpureF μp, matIntegrable_tpow_state _, hge, ?_⟩
      rw [sub_self, Complex.ofReal_zero, zero_smul, sub_zero, hpullF μp hU.2.1]
      apply matInt_psd μp _ (Filter.Eventually.of_forall (fun φ => ?_))
      · intro i j
        refine Integrable.of_bound ?_ 1 ?_
        · exact (Continuous.measurable (by
            simp only [tpow, Matrix.of_apply]
            exact continuous_finsetProd _ (fun t _ => cont_proj_entry _ _))).aestronglyMeasurable
        · filter_upwards [hU.2.1] with φ hφ
          exact tpow_entry_le (proj_state φ hφ) i j
      · rw [tpow_proj_eq]; exact Matrix.posSemidef_vecMulVec_self_star _

end Part4


end W62

/-- **Theorem 1** (Quantum de Finetti representation for states; arXiv:2609.40343v1, Theorem 1,
pp. 3-4). Fix `0 ≤ r ≤ k ≤ n` and let `ρ^{(n)} ∈ 𝒟(ℋ^{⊗n})` be permutation invariant,
`dim ℋ = d ≥ 1`; `Tr_{n-k}` traces out the last `n - k` sites.
1. (3)-(4): there are a probability measure `μ_{nkr}` on `𝒟(ℋ)` and states `ω^{(k,r)}_σ`,
   `(k r)`-almost-iid along `σ`, with `(1 - ε_{nkr}) Tr_{n-k} ρ^{(n)} ≤ ∫ ω^{(k,r)}_σ dμ_{nkr}(σ)`
   for some `ε_{nkr} ≤ (n - k + 1)^{d²-1} exp(-(n-k)(r+1)/n)`.
2. (5), `r = 0`: there are `μ_{nk0}` and `ε_{nk0}` with
   `(1 - ε_{nk0}) Tr_{n-k} ρ^{(n)} ≤ ∫ σ^{⊗k} dμ_{nk0}(σ)`, `ε_{nk0} ≤ d²k/n` (and (4) at `r = 0`).
3. If `ρ^{(n)}` is classical (diagonal in the fixed product basis), (5) holds with `d` in place of
   `d²` and `μ` supported on classical (diagonal) states.
4. If `ρ^{(n)}` is pure, (5) holds with `d` in place of `d²` and `μ` supported on pure states. -/
theorem solution (d n k r : ℕ) (hd : 1 ≤ d) (hrk : r ≤ k) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ) :
    (∃ (μ : Measure (State (Fin d))) (ω : State (Fin d) → Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
        (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ σ : State (Fin d), IsAlmostIID k r σ.1 (ω σ)) ∧
        MatIntegrable μ ω ∧ ε ≤ expBound (d ^ 2) n k r ∧
        (matInt μ ω - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    (∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ MatIntegrable μ (fun σ => tpow k σ.1) ∧
        ε ≤ ((d : ℝ) ^ 2 * k) / n ∧ ε ≤ expBound (d ^ 2) n k 0 ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    ((∀ x y, x ≠ y → ρ x y = 0) →
      ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∀ a b, a ≠ b → σ.1 a b = 0) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    ((∃ ψ : (Fin n → Fin d) → ℂ, IsUnitVec ψ ∧ ρ = proj ψ) →
      ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) :=
  ⟨W62.part1 d n k r hd hrk hkn ρ hρ hperm, W62.part2 d n k hd hkn ρ hρ hperm,
    fun h => W62.part3 d n k hd hkn ρ hρ hperm h, fun h => W62.part4 d n k hd hkn ρ hρ hperm h⟩
