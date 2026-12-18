-- Prove2me | solution 1 for RenyiNonaddAllP.lemma_III_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:08:39.108484+00:00
-- url     : https://prove2.me/submissions/25dd7d58-aed5-40f5-bb79-78893db649bf

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

open RenyiNonaddAllP
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L34

lemma trace_proj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) (H : Matrix B B ℂ) :
    (H * QFairEx.ptraceLeft (P * (X ⊗ₖ (1 : Matrix B B ℂ)))).trace =
      (X * SuperaddPerm.ptrace2 (P * ((1 : Matrix A A ℂ) ⊗ₖ H))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, QFairEx.ptraceLeft, SuperaddPerm.ptrace2,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one,
    mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hR : ∀ a a' : A, ∀ b : B, (∑ a3 : A, ∑ b2 : B,
      X a a' * if a3 = a then P (a', b) (a3, b2) * H b2 b else 0) =
      ∑ b2 : B, X a a' * (P (a', b) (a, b2) * H b2 b) := by
    intro a a' b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hR]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((B × B) × A) × A ≃ ((A × A) × B) × B :=
    { toFun := fun x => (((x.2, x.1.2), x.1.1.2), x.1.1.1)
      invFun := fun y => (((y.2, y.1.2), y.1.1.2), y.1.1.1)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  exact Fintype.sum_equiv e _ _ (fun x => by simp only [e, Equiv.coe_fn_mk]; ring)

end L34
namespace L34

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma spec_set (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    {x : ℝ | x ∈ spec M} = Set.range hM.eigenvalues := by
  ext x
  simp only [Set.mem_setOf_eq, spec, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Set.mem_range, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply,
    RCLike.ofReal_re]
  rfl

lemma lamMax_eq (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : lamMax M = ⨆ i, hM.eigenvalues i := by
  unfold lamMax
  rw [spec_set M hM, sSup_range]

lemma eig_le_lamMax (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i ≤ lamMax M := by
  rw [lamMax_eq M hM]
  exact le_ciSup (Set.finite_range _).bddAbove i

lemma exists_eig_eq [Nonempty ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    ∃ i, hM.eigenvalues i = lamMax M := by
  rw [lamMax_eq M hM]
  exact exists_eq_ciSup_of_finite

/-- `M ≤ l` in the Loewner order iff `λ_max(M) ≤ l`. -/
lemma le_iff_lamMax_le [Nonempty ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (l : ℝ) :
    M ≤ algebraMap ℝ (Matrix ι ι ℂ) l ↔ lamMax M ≤ l := by
  rw [le_algebraMap_iff_spectrum_le (ha := hM.isSelfAdjoint), hM.spectrum_real_eq_range_eigenvalues]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eig_eq M hM
    rw [← hi]
    exact h _ ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact (eig_le_lamMax M hM i).trans h

lemma trace_mul_nonneg' {σ X : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (σ * X).trace := by
  have hσ0 : (0 : Matrix ι ι ℂ) ≤ σ := hσ.nonneg
  have hR : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ
  have hRh : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := (CFC.sqrt_nonneg σ).isSelfAdjoint
  have h1 := (hX.mul_mul_conjTranspose_same (CFC.sqrt σ)).trace_nonneg
  rw [hRh] at h1
  rw [← hR, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.mul_assoc] at h1
  exact h1

end L34
namespace L34

open scoped MatrixOrder

lemma diag_herm {A : Type} [Fintype A] [DecidableEq A] (g : A → ℝ) :
    (Matrix.diagonal (fun i => ((g i : ℝ) : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

lemma invSqrt_facts {A : Type} [Fintype A] [DecidableEq A] (PA : Matrix A A ℂ) (hPA : PA.PosDef) :
    ∃ Si : Matrix A A ℂ, (invSqrt PA).IsHermitian ∧ Si.IsHermitian ∧ invSqrt PA * Si = 1 ∧
      Si * invSqrt PA = 1 ∧ invSqrt PA * PA * invSqrt PA = 1 := by
  have hH := hPA.isHermitian
  set c := Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) hH.eigenvectorUnitary with hc
  have hS : invSqrt PA = c (Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) := by
    unfold invSqrt SuperaddPerm.hermFun
    rw [dif_pos hH]
    rfl
  have hPAeq : PA = c (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hpos : ∀ i, 0 < hH.eigenvalues i := hPA.eigenvalues_pos
  have hherm : ∀ g : A → ℝ, (c (Matrix.diagonal (fun i => ((g i : ℝ) : ℂ)))).IsHermitian := by
    intro g
    have h1 := diag_herm g
    unfold Matrix.IsHermitian at h1 ⊢
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, h1]
  refine ⟨c (Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))), ?_, hherm _, ?_, ?_, ?_⟩
  · rw [hS]
    exact hherm _
  · rw [hS, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one c]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have := Real.sqrt_pos.mpr (hpos i)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ this.ne', Complex.ofReal_one]
  · rw [hS, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one c]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have := Real.sqrt_pos.mpr (hpos i)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ this.ne', Complex.ofReal_one]
  · rw [hS]
    rw [show c (Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) * PA *
        c (Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) =
        c (Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) *
        c (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) *
        c (Matrix.diagonal (fun i => (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) from by
      rw [← hPAeq]]
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← map_one c]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 := Real.sqrt_pos.mpr (hpos i)
    have h2 := Real.mul_self_sqrt (hpos i).le
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ =
      hH.eigenvalues i / (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) by
        field_simp]
    rw [h2, div_self (hpos i).ne', Complex.ofReal_one]

lemma Tmap_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (H : Matrix B B ℂ) (a a' : A) :
    Tmap P H a a' = ∑ b, ∑ b2, P (a, b) (a', b2) * H b2 b := by
  simp only [Tmap, SuperaddPerm.ptrace2, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Tmap_herm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (hP : P.IsHermitian) (H : Matrix B B ℂ) (hH : H.IsHermitian) :
    (Tmap P H).IsHermitian := by
  ext a a'
  rw [Matrix.conjTranspose_apply, Tmap_apply, Tmap_apply, star_sum]
  simp only [star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b2 _ => ?_
  have e1 : star (P (a', b2) (a, b)) = P (a, b) (a', b2) := by
    rw [← Matrix.conjTranspose_apply P, hP.eq]
  have e2 : star (H b b2) = H b2 b := by
    rw [← Matrix.conjTranspose_apply H, hH.eq]
  rw [e1, e2]

lemma Tmap_sub {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Matrix (A × B) (A × B) ℂ) (H : Matrix B B ℂ) (l : ℝ) :
    Tmap P (H - ((l : ℝ) : ℂ) • (1 : Matrix B B ℂ)) = Tmap P H - ((l : ℝ) : ℂ) • SuperaddPerm.ptrace2 P := by
  ext a a'
  simp only [Tmap, SuperaddPerm.ptrace2, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end L34
namespace L34

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma attain [Nonempty ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    ∃ σ : Matrix ι ι ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ (σ * M).trace.re = lamMax M := by
  obtain ⟨i, hi⟩ := exists_eig_eq M hM
  set v : ι → ℂ := ⇑(hM.eigenvectorBasis i) with hv
  refine ⟨Matrix.vecMulVec v (star v), Matrix.posSemidef_vecMulVec_self_star v, ?_, ?_⟩
  · have hn : ‖hM.eigenvectorBasis i‖ = 1 := (hM.eigenvectorBasis).orthonormal.1 i
    have h1 : ∑ j, ‖v j‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_eq (hM.eigenvectorBasis i)
      rw [hn, eq_comm, Real.sqrt_eq_one] at this
      exact this
    have h2 : (Matrix.vecMulVec v (star v)).trace = ∑ j, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      try push_cast
    rw [h2, ← Complex.ofReal_sum, h1, Complex.ofReal_one]
  · have h3 : (Matrix.vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h3, ← hi, hM.eigenvalues_eq i]
    rfl

end L34

open scoped MatrixOrder in
/-- **Lemma III.4** (arXiv:2607.15210v2, p. 8). If `P_A = Tr_B P` is invertible, then for every
Hermitian `H`, `h_{Φ_P(D_n)}(H) = λ_max(P_A^{-1/2} T(H) P_A^{-1/2}) = inf{λ : λ_max(T(H − λI_k)) ≤ 0}`
(30), `T(H) = Tr_B(P(I_n ⊗ H))`. Stated for every projection `P` (every realization). -/
theorem solution (n k : ℕ) (P : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (hP : IsProj P)
    (hinv : (SuperaddPerm.ptrace2 P).PosDef) (H : Matrix (Fin k) (Fin k) ℂ) (hH : H.IsHermitian) :
    SuperaddPerm.supportFn (projChannel P '' {ρ | SuperaddPerm.IsDensity ρ}) H =
        lamMax (invSqrt (SuperaddPerm.ptrace2 P) * Tmap P H * invSqrt (SuperaddPerm.ptrace2 P)) ∧
      lamMax (invSqrt (SuperaddPerm.ptrace2 P) * Tmap P H * invSqrt (SuperaddPerm.ptrace2 P)) =
        sInf {l : ℝ | lamMax (Tmap P (H - ((l : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))) ≤ 0} := by
  classical
  set PA := SuperaddPerm.ptrace2 P with hPA
  set S := invSqrt PA with hS
  set TH := Tmap P H with hTH
  set M := S * TH * S with hM
  obtain ⟨Si, hSh, hSih, hSSi, hSiS, hSPS⟩ := L34.invSqrt_facts PA hinv
  have hTHh : TH.IsHermitian := L34.Tmap_herm P hP.1 H hH
  have hMh : M.IsHermitian := by
    unfold Matrix.IsHermitian at hSh hTHh ⊢
    rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh, hTHh, Matrix.mul_assoc]
  have hval : ∀ ρ, (H * projChannel P ρ).trace.re = (ρᵀ * M).trace.re := by
    intro ρ
    unfold projChannel
    rw [L34.trace_proj]
    congr 1
    rw [show SuperaddPerm.ptrace2 (P * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ H)) = TH from rfl, hM]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S]
    simp only [Matrix.mul_assoc]
    rfl
  have hXh : ∀ l : ℝ, (TH - ((l : ℝ) : ℂ) • PA).IsHermitian := by
    intro l
    have h1 : (((l : ℝ) : ℂ) • PA).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hinv.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
    exact hTHh.sub h1
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no states at all
    subst hn
    have hL : ∀ X : Matrix (Fin 0) (Fin 0) ℂ, X.IsHermitian → lamMax X = 0 := by
      intro X hX
      rw [L34.lamMax_eq X hX]
      exact Real.iSup_of_isEmpty _
    have hD : {ρ : Matrix (Fin 0) (Fin 0) ℂ | SuperaddPerm.IsDensity ρ} = ∅ := by
      ext ρ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := h.2
      simp [Matrix.trace] at this
    refine ⟨?_, ?_⟩
    · rw [hD, hL M hMh]
      simp [SuperaddPerm.supportFn]
    · rw [hL M hMh]
      have hset : {l : ℝ | lamMax (Tmap P (H - ((l : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))) ≤ 0} =
          Set.univ := by
        ext l
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [L34.Tmap_sub, hL _ (hXh l)]
      rw [hset, Real.sInf_univ]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_⟩
  · -- part 1
    unfold SuperaddPerm.supportFn
    rw [Set.image_image]
    simp_rw [hval]
    apply IsGreatest.csSup_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨σ, hσ, htr, hval'⟩ := L34.attain M hMh
      refine ⟨σᵀ, ⟨hσ.transpose, by rw [Matrix.trace_transpose]; exact htr⟩, ?_⟩
      simp only [Matrix.transpose_transpose]
      exact hval'
    · rintro _ ⟨ρ, ⟨hρ, htr⟩, rfl⟩
      have hle := (L34.le_iff_lamMax_le M hMh (lamMax M)).mpr le_rfl
      have hpsd : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (lamMax M) - M).PosSemidef :=
        Matrix.le_iff.mp hle
      have h0 := L34.trace_mul_nonneg' hρ.transpose hpsd
      rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_transpose, htr] at h0
      have h1 := (Complex.le_def.mp h0).1
      simp only [Complex.zero_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im, mul_one, mul_zero,
        sub_zero] at h1
      linarith
  · -- part 2
    have hset : {l : ℝ | lamMax (Tmap P (H - ((l : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))) ≤ 0} =
        Set.Ici (lamMax M) := by
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_Ici]
      rw [L34.Tmap_sub, ← hTH, ← hPA]
      rw [← L34.le_iff_lamMax_le _ (hXh l) 0, map_zero, ← L34.le_iff_lamMax_le M hMh l]
      have hconj : S * (TH - ((l : ℝ) : ℂ) • PA) * S = M - algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) l := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, hSPS, hM]
        rw [show ((l : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = l • (1 : Matrix (Fin n) (Fin n) ℂ) by
          rw [← Complex.coe_smul]]
      have hstarS : star S = S := by rw [Matrix.star_eq_conjTranspose]; exact hSh
      have hstarSi : star Si = Si := by rw [Matrix.star_eq_conjTranspose]; exact hSih
      constructor
      · intro h
        have h1 := star_left_conjugate_le_conjugate h S
        rw [hstarS, Matrix.mul_zero, Matrix.zero_mul, hconj] at h1
        exact sub_nonpos.mp h1
      · intro h
        have h1 : M - algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) l ≤ 0 := sub_nonpos.mpr h
        rw [← hconj] at h1
        have h2 := star_left_conjugate_le_conjugate h1 Si
        rw [hstarSi, Matrix.mul_zero, Matrix.zero_mul] at h2
        have e : Si * (S * (TH - ((l : ℝ) : ℂ) • PA) * S) * Si = TH - ((l : ℝ) : ℂ) • PA := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSiS, Matrix.one_mul, Matrix.mul_assoc, hSSi,
            Matrix.mul_one]
        rw [e] at h2
        exact h2
    rw [hset, csInf_Ici]
