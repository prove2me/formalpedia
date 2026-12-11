-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T09:30:20.440782+00:00
-- url     : https://prove2.me/submissions/12af8fa8-8656-4ccd-862c-b99084939aa1

import Mathlib
import Definitions.hex_02.hex_8f.Def_QAlgorithms_OptimalQLSPPaper_EnlargedSystem

set_option autoImplicit false

open scoped Matrix ComplexConjugate ComplexOrder

namespace Prop7Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

private lemma specNorm_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    specNorm (1 : Matrix ι ι ℂ) = 1 := by
  change ‖(1 : Matrix ι ι ℂ)‖ = 1
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]

private lemma rowSupport_card {N d : ℕ} {ν : Fin N → Fin d → Fin N}
    (hν_inj : ∀ i, Function.Injective (ν i)) (j : Fin N) :
    (rowSupport ν j).card = d := by
  unfold rowSupport
  rw [Finset.card_image_of_injective _ (hν_inj j), Finset.card_fin]

lemma enlT_conjTranspose_mul_enlT {N d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hν : IsLocationFunction A ν) :
    (enlT ν)ᴴ * enlT ν = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjj : j₁ = j₂
  · subst hjj
    simp only [if_true]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j₁]
    · have hinv : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
        rw [← mul_inv]
        congr 1
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
      have hsum : ∑ i : Fin N, (enlT ν)ᴴ j₁ (i, j₁) * enlT ν (i, j₁) j₁ =
          ∑ i : Fin N, if i ∈ rowSupport ν j₁ then (d : ℂ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply]
        by_cases hi : i ∈ rowSupport ν j₁
        · have hstar : star ((Real.sqrt d : ℂ))⁻¹ = ((Real.sqrt d : ℂ))⁻¹ := by simp
          simp only [enlT, Matrix.of_apply, true_and, hi, if_true, hstar, hinv]
        · simp [enlT, hi]
      calc ∑ i : Fin N, (enlT ν)ᴴ j₁ (i, j₁) * enlT ν (i, j₁) j₁
          = ∑ i : Fin N, if i ∈ rowSupport ν j₁ then (d : ℂ)⁻¹ else 0 := hsum
        _ = ∑ _i ∈ rowSupport ν j₁, (d : ℂ)⁻¹ := by
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp
        _ = ((rowSupport ν j₁).card : ℂ) * (d : ℂ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (d : ℂ) * (d : ℂ)⁻¹ := by rw [rowSupport_card hν.1 j₁]
        _ = 1 := by
            refine mul_inv_cancel₀ ?_
            exact Nat.cast_ne_zero.mpr (by omega)
    · intro j _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [enlT, Matrix.conjTranspose_apply, hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j₁))
  · simp only [if_neg hjj]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.2 = j₁
    · have hp2 : p.2 ≠ j₂ := by rw [hp]; exact hjj
      simp [enlT, Matrix.conjTranspose_apply, hp2]
    · simp [enlT, Matrix.conjTranspose_apply, hp]

private lemma specNorm_enlT_eq_one {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N}
    (hν : IsLocationFunction A ν) :
    specNorm (enlT ν) = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmul : (enlT ν)ᴴ * enlT ν = 1 := enlT_conjTranspose_mul_enlT hd hν
  have hsq : specNorm (enlT ν) * specNorm (enlT ν) = 1 := by
    change ‖enlT ν‖ * ‖enlT ν‖ = 1
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul]
    exact specNorm_one_eq_one
  have hnn : 0 ≤ specNorm (enlT ν) := norm_nonneg (enlT ν)
  nlinarith

private lemma enlF_conjTranspose_mul_enlF {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {ν : Fin N → Fin d → Fin N} (hν : IsLocationFunction A ν) :
    (enlF A ν)ᴴ * enlF A ν = Matrix.diagonal fun i => ((∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  ext i₁ i₂
  rw [Matrix.mul_apply]
  by_cases hii : i₁ = i₂
  · subst hii
    simp only [Matrix.diagonal_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i₁]
    · push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ rowSupport ν i₁
      · simp only [Matrix.conjTranspose_apply, enlF, Matrix.of_apply, true_and, hj, if_true]
        have hst : star (conj (A i₁ j)) = A i₁ j := by rw [← Complex.star_def, star_star]
        rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · have hzero : A i₁ j = 0 := by
          by_contra hnz
          exact hj (hν.2 i₁ j hnz)
        simp [enlF, Matrix.conjTranspose_apply, hj, hzero]
    · intro p1 _ hne
      refine Finset.sum_eq_zero fun p2 _ => ?_
      simp [enlF, Matrix.conjTranspose_apply, hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₁))
  · simp only [Matrix.diagonal_apply, if_neg hii]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.1 = i₁
    · have hp2 : p.1 ≠ i₂ := by rw [hp]; exact hii
      simp [enlF, Matrix.conjTranspose_apply, hp2]
    · simp [enlF, Matrix.conjTranspose_apply, hp]

private lemma row_sq_sum_le_specNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hHerm : A.IsHermitian) (i : Fin N) :
    ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ specNorm A ^ 2 := by
  let e : EuclideanSpace ℂ (Fin N) := PiLp.single 2 i (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hmv : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ≤ specNorm A := by
    have hle := A.l2_opNorm_mulVec e
    change ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ≤ specNorm A * ‖e‖ at hle
    simpa [he] using hle
  have hsq : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤ specNorm A ^ 2 :=
    by nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))]
  have hcol : ∑ j : Fin N, ‖A j i‖ ^ 2 =
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp e) : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (A *ᵥ WithLp.ofLp e) j = A j i := by
      change (A *ᵥ Pi.single i (1 : ℂ)) j = A j i
      rw [Matrix.mulVec_single_one]
      rfl
    simp [h1]
  have hsym : ∑ j : Fin N, ‖A i j‖ ^ 2 = ∑ j : Fin N, ‖A j i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hHerm.eq i) j
    rw [← hij, norm_star]
  linarith

lemma one_sub_enlF_mul_posSemidef {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {ν : Fin N → Fin d → Fin N} (hH : A.IsHermitian) (hν : IsLocationFunction A ν)
    (h1 : specNorm A ≤ 1) :
    (1 - (enlF A ν)ᴴ * enlF A ν).PosSemidef := by
  rw [enlF_conjTranspose_mul_enlF hν, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  intro i
  have hrow : ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ 1 := by
    calc ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ specNorm A ^ 2 := row_sq_sum_le_specNorm_sq A hH i
      _ ≤ 1 ^ 2 := by nlinarith [show 0 ≤ specNorm A from norm_nonneg A]
      _ = 1 := one_pow 2
  have hre : (0 : ℝ) ≤ 1 - ∑ j : Fin N, ‖A i j‖ ^ 2 := sub_nonneg.mpr hrow
  have hsub : (1 : ℂ) - ((∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ) =
      (((1 - ∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hsub, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hre, rfl⟩

private lemma specNorm_enlF_le_one {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {ν : Fin N → Fin d → Fin N} (hH : A.IsHermitian) (hν : IsLocationFunction A ν)
    (h1 : specNorm A ≤ 1) :
    specNorm (enlF A ν) ≤ 1 := by
  have hdiag : specNorm ((enlF A ν)ᴴ * enlF A ν) ≤ 1 := by
    rw [enlF_conjTranspose_mul_enlF hν]
    change ‖Matrix.diagonal fun i => ((∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hrow : ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ 1 := by
      calc ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ specNorm A ^ 2 := row_sq_sum_le_specNorm_sq A hH i
        _ ≤ 1 ^ 2 := by nlinarith [show 0 ≤ specNorm A from norm_nonneg A]
        _ = 1 := one_pow 2
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hrow
  have hsq : specNorm (enlF A ν) * specNorm (enlF A ν) ≤ 1 := by
    change ‖enlF A ν‖ * ‖enlF A ν‖ ≤ 1
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact hdiag
  have hnn : 0 ≤ specNorm (enlF A ν) := norm_nonneg (enlF A ν)
  nlinarith

lemma enlF_conjTranspose_mul_enlT {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {ν : Fin N → Fin d → Fin N} (hH : A.IsHermitian) (hν : IsLocationFunction A ν) :
    (enlF A ν)ᴴ * enlT ν = ((Real.sqrt d : ℂ))⁻¹ • A := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hA : A i j = 0
      · simp [enlF, enlT, Matrix.conjTranspose_apply, hA]
      · have hj : j ∈ rowSupport ν i := hν.2 i j hA
        have hAji : A j i ≠ 0 := by
          have hij : star (A i j) = A j i := by
            simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq j) i
          intro hzero
          rw [hzero] at hij
          exact hA (star_eq_zero.mp hij)
        have hi : i ∈ rowSupport ν j := hν.2 j i hAji
        simp only [Matrix.conjTranspose_apply, enlF, enlT, Matrix.of_apply, true_and, hj, hi,
          if_true]
        rw [← Complex.star_def, star_star, mul_comm]
    · intro p2 _ hp2
      simp [enlT, hp2]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · intro p1 _ hp1
    refine Finset.sum_eq_zero fun p2 _ => ?_
    simp [enlF, Matrix.conjTranspose_apply, hp1]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

noncomputable def enlR {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks
    ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)))
    ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹))
    (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
    ((Real.sqrt d : ℂ) • A⁻¹)

lemma enlL_mul_enlR {N d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin N) (Fin N) ℂ}
    {ν : Fin N → Fin d → Fin N} (hH : A.IsHermitian) (hA : IsUnit A)
    (hν : IsLocationFunction A ν) :
    enlL A ν * enlR A ν = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_ne : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd_pos))
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hs2d : (Real.sqrt (2 * (d : ℝ)) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt d : ℂ) := by
    rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hFT : (enlF A ν)ᴴ * enlT ν = ((Real.sqrt d : ℂ))⁻¹ • A :=
    enlF_conjTranspose_mul_enlT hH hν
  unfold enlL enlR
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hs2_ne,
      one_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hcoeff : ((Real.sqrt 2 : ℂ))⁻¹ * (Real.sqrt (2 * (d : ℝ)) : ℂ) = (Real.sqrt d : ℂ) := by
      rw [hs2d, ← mul_assoc, inv_mul_cancel₀ hs2_ne, one_mul]
    rw [hcoeff, Matrix.mul_assoc]
    simp only [sub_add_cancel]
  · rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_neg_cancel]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, smul_eq_zero]
    right
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    have hprod : (enlF A ν)ᴴ * (enlT ν * A⁻¹ * (enlF A ν)ᴴ) =
        ((Real.sqrt d : ℂ))⁻¹ • (enlF A ν)ᴴ := by
      calc (enlF A ν)ᴴ * (enlT ν * A⁻¹ * (enlF A ν)ᴴ)
          = ((enlF A ν)ᴴ * enlT ν) * A⁻¹ * (enlF A ν)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (((Real.sqrt d : ℂ))⁻¹ • A) * A⁻¹ * (enlF A ν)ᴴ := by rw [hFT]
        _ = ((Real.sqrt d : ℂ))⁻¹ • ((A * A⁻¹) * (enlF A ν)ᴴ) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((Real.sqrt d : ℂ))⁻¹ • (enlF A ν)ᴴ := by rw [hAAinv, Matrix.one_mul]
    rw [hprod, smul_smul, mul_inv_cancel₀ hsd_ne, one_smul, sub_self]
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc, hFT, Matrix.smul_mul,
      hAAinv, smul_smul, mul_inv_cancel₀ hsd_ne, one_smul]

private lemma one_le_kappa {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} {kappa : ℝ}
    (hA : IsUnit A) (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa) :
    1 ≤ kappa := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have h1le : (1 : ℝ) ≤ specNorm A * specNorm A⁻¹ := by
    calc (1 : ℝ) = specNorm (1 : Matrix (Fin N) (Fin N) ℂ) := specNorm_one_eq_one.symm
      _ = specNorm (A * A⁻¹) := by rw [hAAinv]
      _ ≤ specNorm A * specNorm A⁻¹ := Matrix.l2_opNorm_mul A A⁻¹
  have hnnA : 0 ≤ specNorm A := norm_nonneg A
  have hnnAi : 0 ≤ specNorm A⁻¹ := norm_nonneg A⁻¹
  nlinarith

private lemma euclidean_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (x : EuclideanSpace ℂ (α ⊕ β)) :
    ‖x‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun a : α => x (Sum.inl a)) : EuclideanSpace ℂ α)‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun b : β => x (Sum.inr b)) : EuclideanSpace ℂ β)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

private lemma specNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ C * ‖x‖) :
    specNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma specNorm_fromBlocks_le {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α γ ℂ) (B : Matrix α δ ℂ) (C : Matrix β γ ℂ) (D : Matrix β δ ℂ) :
    specNorm (Matrix.fromBlocks A B C D) ≤
      Real.sqrt (specNorm A ^ 2 + specNorm B ^ 2 + specNorm C ^ 2 + specNorm D ^ 2) := by
  refine specNorm_le_of_mulVec_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set x₁ : EuclideanSpace ℂ γ := WithLp.toLp 2 (fun i => x (Sum.inl i))
  set x₂ : EuclideanSpace ℂ δ := WithLp.toLp 2 (fun j => x (Sum.inr j))
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := euclidean_sum_norm_sq x
  set y₁ : EuclideanSpace ℂ α :=
    WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₁) + WithLp.toLp 2 (B *ᵥ WithLp.ofLp x₂)
  set y₂ : EuclideanSpace ℂ β :=
    WithLp.toLp 2 (C *ᵥ WithLp.ofLp x₁) + WithLp.toLp 2 (D *ᵥ WithLp.ofLp x₂)
  set y : EuclideanSpace ℂ (α ⊕ β) := WithLp.toLp 2 (Matrix.fromBlocks A B C D *ᵥ WithLp.ofLp x)
  have hy_inl : ∀ i : α, y (Sum.inl i) = y₁ i := fun i => by
    simp [y, y₁, Matrix.fromBlocks_mulVec, x₁, x₂, Function.comp_def]
  have hy_inr : ∀ j : β, y (Sum.inr j) = y₂ j := fun j => by
    simp [y, y₂, Matrix.fromBlocks_mulVec, x₁, x₂, Function.comp_def]
  have hy_sq : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hy_inl, hy_inr]
  have hAx₁ : ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x₁) : EuclideanSpace ℂ α)‖ ≤ specNorm A * ‖x₁‖ :=
    A.l2_opNorm_mulVec x₁
  have hBx₂ : ‖(WithLp.toLp 2 (B *ᵥ WithLp.ofLp x₂) : EuclideanSpace ℂ α)‖ ≤ specNorm B * ‖x₂‖ :=
    B.l2_opNorm_mulVec x₂
  have hCx₁ : ‖(WithLp.toLp 2 (C *ᵥ WithLp.ofLp x₁) : EuclideanSpace ℂ β)‖ ≤ specNorm C * ‖x₁‖ :=
    C.l2_opNorm_mulVec x₁
  have hDx₂ : ‖(WithLp.toLp 2 (D *ᵥ WithLp.ofLp x₂) : EuclideanSpace ℂ β)‖ ≤ specNorm D * ‖x₂‖ :=
    D.l2_opNorm_mulVec x₂
  have hy₁ : ‖y₁‖ ≤ specNorm A * ‖x₁‖ + specNorm B * ‖x₂‖ :=
    (norm_add_le _ _).trans (add_le_add hAx₁ hBx₂)
  have hy₂ : ‖y₂‖ ≤ specNorm C * ‖x₁‖ + specNorm D * ‖x₂‖ :=
    (norm_add_le _ _).trans (add_le_add hCx₁ hDx₂)
  have hy₁_sq : ‖y₁‖ ^ 2 ≤ (specNorm A ^ 2 + specNorm B ^ 2) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
    have h1 : ‖y₁‖ ^ 2 ≤ (specNorm A * ‖x₁‖ + specNorm B * ‖x₂‖) ^ 2 := by
      nlinarith [norm_nonneg y₁]
    nlinarith [sq_nonneg (specNorm A * ‖x₂‖ - specNorm B * ‖x₁‖)]
  have hy₂_sq : ‖y₂‖ ^ 2 ≤ (specNorm C ^ 2 + specNorm D ^ 2) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
    have h2 : ‖y₂‖ ^ 2 ≤ (specNorm C * ‖x₁‖ + specNorm D * ‖x₂‖) ^ 2 := by
      nlinarith [norm_nonneg y₂]
    nlinarith [sq_nonneg (specNorm C * ‖x₂‖ - specNorm D * ‖x₁‖)]
  refine (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hy_sq, hx]
  linarith

private lemma specNorm_fromBlocks_sq_le {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    (A : Matrix α γ ℂ) (B : Matrix α δ ℂ) (C : Matrix β γ ℂ) (D : Matrix β δ ℂ) :
    specNorm (Matrix.fromBlocks A B C D) ^ 2 ≤
      specNorm A ^ 2 + specNorm B ^ 2 + specNorm C ^ 2 + specNorm D ^ 2 := by
  have h := specNorm_fromBlocks_le A B C D
  have hsq : specNorm (Matrix.fromBlocks A B C D) ^ 2 ≤
      Real.sqrt (specNorm A ^ 2 + specNorm B ^ 2 + specNorm C ^ 2 + specNorm D ^ 2) ^ 2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
  rwa [Real.sq_sqrt (by positivity)] at hsq

lemma cond_enlL_bound {N d : ℕ} (hN : 0 < N) (hd : 1 ≤ d)
    {A : Matrix (Fin N) (Fin N) ℂ} {ν : Fin N → Fin d → Fin N} {kappa : ℝ}
    (hH : A.IsHermitian) (hA : IsUnit A) (hν : IsLocationFunction A ν)
    (h1 : specNorm A ≤ 1) (hk : specNorm A⁻¹ ≤ kappa) :
    specNorm (enlL A ν) * specNorm (enlL A ν)⁻¹ ≤ 5 * kappa * Real.sqrt d := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  have hT : specNorm (enlT ν) = 1 := specNorm_enlT_eq_one hN hd hν
  have hF : specNorm (enlF A ν) ≤ 1 := specNorm_enlF_le_one hH hν h1
  have hFh : specNorm (enlF A ν)ᴴ ≤ 1 := by
    change ‖(enlF A ν)ᴴ‖ ≤ 1
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hF
  have hk1 : 1 ≤ kappa := one_le_kappa hN hA h1 hk
  have hsd1 : 1 ≤ Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt hd1
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL_sq : specNorm (enlL A ν) ^ 2 ≤ 2 := by
    unfold enlL
    have hfb := specNorm_fromBlocks_sq_le
      (((Real.sqrt 2 : ℂ))⁻¹ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ))
      (-(((Real.sqrt 2 : ℂ))⁻¹ • enlT ν))
      (enlF A ν)ᴴ
      (0 : Matrix (Fin N) (Fin N) ℂ)
    have h11 : specNorm (((Real.sqrt 2 : ℂ))⁻¹ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) =
        (Real.sqrt 2)⁻¹ := by
      change ‖((Real.sqrt 2 : ℂ))⁻¹ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)‖ = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs20]
      change (Real.sqrt 2)⁻¹ * specNorm (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = _
      rw [specNorm_one_eq_one, mul_one]
    have h12 : specNorm (-(((Real.sqrt 2 : ℂ))⁻¹ • enlT ν)) = (Real.sqrt 2)⁻¹ := by
      change ‖-(((Real.sqrt 2 : ℂ))⁻¹ • enlT ν)‖ = _
      rw [norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs20]
      change (Real.sqrt 2)⁻¹ * specNorm (enlT ν) = _
      rw [hT, mul_one]
    have h21 : specNorm (enlF A ν)ᴴ ^ 2 ≤ 1 := by
      nlinarith [show 0 ≤ specNorm (enlF A ν)ᴴ from norm_nonneg _]
    have h22 : specNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      change ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ = 0
      exact norm_zero
    have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, hs2_sq]
      norm_num
    rw [h11, h12, h22, hinv_sq] at hfb
    linarith
  have hinv_eq : (enlL A ν)⁻¹ = enlR A ν :=
    Matrix.inv_eq_right_inv (enlL_mul_enlR hd hH hA hν)
  set K : ℝ := kappa * Real.sqrt d
  have hK1 : 1 ≤ K := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  have hR_sq : specNorm (enlR A ν) ^ 2 ≤ 12 * K ^ 2 := by
    unfold enlR
    have hfb := specNorm_fromBlocks_sq_le
      ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)))
      ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹))
      (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
      ((Real.sqrt d : ℂ) • A⁻¹)
    have hTAF : specNorm (enlT ν * A⁻¹ * (enlF A ν)ᴴ) ≤ kappa := by
      calc specNorm (enlT ν * A⁻¹ * (enlF A ν)ᴴ)
          ≤ specNorm (enlT ν * A⁻¹) * specNorm (enlF A ν)ᴴ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (specNorm (enlT ν) * specNorm A⁻¹) * specNorm (enlF A ν)ᴴ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * kappa) * 1 := by
            rw [hT]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hk zero_le_one) hFh
              (norm_nonneg _) (by positivity)
        _ = kappa := by ring
    have hR11 : specNorm ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ))) ≤
        2 * Real.sqrt 2 * K := by
      have h1sub : specNorm (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)) ≤
          1 + Real.sqrt d * kappa := by
        change ‖(1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) -
            (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)‖ ≤ _
        refine (norm_sub_le _ _).trans ?_
        have h1norm : ‖(1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)‖ = 1 := specNorm_one_eq_one
        have hsn : ‖(Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)‖ ≤ Real.sqrt d * kappa := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsd0]
          exact mul_le_mul_of_nonneg_left hTAF hsd0
        linarith
      change ‖(Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ))‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs20]
      change Real.sqrt 2 * specNorm (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)) ≤ _
      have h2K : 1 + Real.sqrt d * kappa ≤ 2 * K := by
        dsimp [K]
        linarith
      exact mul_le_mul_of_nonneg_left (h1sub.trans h2K) hs20 |>.trans_eq (by ring)
    have hR12 : specNorm ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹)) ≤ K := by
      change ‖(Real.sqrt d : ℂ) • (enlT ν * A⁻¹)‖ ≤ K
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsd0]
      have hTA : ‖enlT ν * A⁻¹‖ ≤ kappa := by
        calc ‖enlT ν * A⁻¹‖ ≤ ‖enlT ν‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul _ _
          _ = 1 * specNorm A⁻¹ := by rw [← hT]; rfl
          _ ≤ kappa := by linarith
      simpa [K, mul_comm] using mul_le_mul_of_nonneg_left hTA hsd0
    have hR21 : specNorm (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ))) ≤
        Real.sqrt 2 * K := by
      change ‖-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ))‖ ≤ _
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h2d : Real.sqrt (2 * (d : ℝ)) = Real.sqrt 2 * Real.sqrt d :=
        Real.sqrt_mul (by norm_num) _
      have hAF : ‖A⁻¹ * (enlF A ν)ᴴ‖ ≤ kappa := by
        calc ‖A⁻¹ * (enlF A ν)ᴴ‖ ≤ ‖A⁻¹‖ * ‖(enlF A ν)ᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ kappa * 1 := by exact mul_le_mul hk hFh (norm_nonneg _) (by positivity)
          _ = kappa := mul_one _
      rw [h2d]
      calc Real.sqrt 2 * Real.sqrt d * ‖A⁻¹ * (enlF A ν)ᴴ‖
          ≤ Real.sqrt 2 * Real.sqrt d * kappa := by
            exact mul_le_mul_of_nonneg_left hAF (by positivity)
        _ = Real.sqrt 2 * K := by dsimp [K]; ring
    have hR22 : specNorm ((Real.sqrt d : ℂ) • A⁻¹) ≤ K := by
      change ‖(Real.sqrt d : ℂ) • A⁻¹‖ ≤ K
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsd0]
      have hk' : ‖A⁻¹‖ ≤ kappa := hk
      simpa [K, mul_comm] using mul_le_mul_of_nonneg_left hk' hsd0
    have hR11_sq : specNorm ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ))) ^ 2 ≤
        8 * K ^ 2 := by
      calc specNorm ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ))) ^ 2
          ≤ (2 * Real.sqrt 2 * K) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hR11
        _ = 4 * Real.sqrt 2 ^ 2 * K ^ 2 := by ring
        _ = 8 * K ^ 2 := by rw [hs2_sq]; ring
    have hR12_sq : specNorm ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹)) ^ 2 ≤ K ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hK0).mpr hR12
    have hR21_sq : specNorm (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ))) ^ 2 ≤
        2 * K ^ 2 := by
      calc specNorm (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ))) ^ 2
          ≤ (Real.sqrt 2 * K) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hR21
        _ = Real.sqrt 2 ^ 2 * K ^ 2 := by ring
        _ = 2 * K ^ 2 := by rw [hs2_sq]
    have hR22_sq : specNorm ((Real.sqrt d : ℂ) • A⁻¹) ^ 2 ≤ K ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hK0).mpr hR22
    linarith
  rw [hinv_eq]
  have hprod_sq : (specNorm (enlL A ν) * specNorm (enlR A ν)) ^ 2 ≤ (5 * K) ^ 2 := by
    calc (specNorm (enlL A ν) * specNorm (enlR A ν)) ^ 2
        = specNorm (enlL A ν) ^ 2 * specNorm (enlR A ν) ^ 2 := by ring
      _ ≤ 2 * (12 * K ^ 2) := by
          exact mul_le_mul hL_sq hR_sq (sq_nonneg _) (by positivity)
      _ ≤ 25 * K ^ 2 := by nlinarith [sq_nonneg K]
      _ = (5 * K) ^ 2 := by ring
  have hle : specNorm (enlL A ν) * specNorm (enlR A ν) ≤ 5 * K :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp hprod_sq
  simpa [K, mul_assoc] using hle

end Prop7Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ), 0 < N → 1 ≤ d →
      ∀ (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) (kappa : ℝ),
        A.IsHermitian → IsUnit A → IsLocationFunction A ν →
        specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
        (enlT ν)ᴴ * enlT ν = 1 ∧
        (1 - (enlF A ν)ᴴ * enlF A ν).PosSemidef ∧
        (enlF A ν)ᴴ * enlT ν = ((Real.sqrt d : ℂ))⁻¹ • A ∧
        enlL A ν * Matrix.fromBlocks
            ((Real.sqrt 2 : ℂ) • (1 - (Real.sqrt d : ℂ) • (enlT ν * A⁻¹ * (enlF A ν)ᴴ)))
            ((Real.sqrt d : ℂ) • (enlT ν * A⁻¹))
            (-((Real.sqrt (2 * d) : ℂ) • (A⁻¹ * (enlF A ν)ᴴ)))
            ((Real.sqrt d : ℂ) • A⁻¹) = 1 ∧
        specNorm (enlL A ν) * specNorm (enlL A ν)⁻¹ ≤ C * kappa * Real.sqrt d := by
  refine ⟨5, by norm_num, fun N d hN hd A ν kappa hH hA hν h1 hk => ?_⟩
  refine ⟨Prop7Proof.enlT_conjTranspose_mul_enlT hd hν,
    Prop7Proof.one_sub_enlF_mul_posSemidef hH hν h1,
    Prop7Proof.enlF_conjTranspose_mul_enlT hH hν,
    Prop7Proof.enlL_mul_enlR hd hH hA hν,
    Prop7Proof.cond_enlL_bound hN hd hH hA hν h1 hk⟩
