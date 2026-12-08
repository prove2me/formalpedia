-- Prove2me | solution 1 for SchmidtNonAdd.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:38:32.47854+00:00
-- url     : https://prove2.me/submissions/76a360c4-6d80-41f8-8058-cdff5bba0481

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_85.hex_05.Thm_SchmidtNonAdd_proposition_1

open Filter Topology SchmidtNonAdd
open scoped Matrix ComplexOrder

noncomputable section

private lemma proj_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [proj, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    let z : ℂ := ∑ j, star (v j) * x j
    have hmul : star x ⬝ᵥ (proj v) *ᵥ x = star z * z := by
      simp only [z, dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_zero, ← Complex.ofReal_pow, Complex.real_le_real]
    exact sq_nonneg _

private lemma isDensityMatrix_proj {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    QAlgorithms.IsDensityMatrix (proj v) := by
  refine ⟨proj_posSemidef v, ?_⟩
  have htr : (proj v).trace = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [htr, hv, Complex.ofReal_one]

private lemma coherenceRankVec_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    coherenceRankVec v = (Finset.univ.filter fun i => v i ≠ 0).card := by
  unfold coherenceRankVec
  have hsupp : Function.support v = ↑(Finset.univ.filter fun i => v i ≠ 0) := by
    ext i; simp [Function.mem_support]
  rw [hsupp, Set.ncard_coe_finset]

private lemma coherenceRankVec_pos_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℂ} (hv : IsUnitVec v) : 0 < coherenceRankVec v := by
  rw [coherenceRankVec_eq_card, Finset.card_pos]
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hv0 : ∀ i, v i = 0 := by
    intro i
    by_contra hne
    have : i ∈ Finset.univ.filter fun j => v j ≠ 0 := by simp [hne]
    rw [h] at this
    exact Finset.notMem_empty i this
  have hsum : ∑ i, ‖v i‖ ^ 2 = 0 := by simp [hv0]
  unfold IsUnitVec at hv
  rw [hsum] at hv
  norm_num at hv

private lemma dephase_proj_isHermitian {ι : Type*} [DecidableEq ι] (v : ι → ℂ) :
    (dephase (proj v)).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply, dephase, proj, mul_comm]
  · simp [Matrix.conjTranspose_apply, dephase, h, Ne.symm h]

private lemma r_dephase_proj_sub_proj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    ((coherenceRankVec v : ℂ) • dephase (proj v) - proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · have h1 : ((coherenceRankVec v : ℂ) • dephase (proj v)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (dephase_proj_isHermitian v).eq]
      simp
    exact h1.sub (proj_posSemidef v).isHermitian
  · intro x
    let S := Finset.univ.filter fun i => v i ≠ 0
    have hcard : coherenceRankVec v = S.card := coherenceRankVec_eq_card v
    have hq1 : star x ⬝ᵥ dephase (proj v) *ᵥ x =
        ((∑ i ∈ S, ‖star (v i) * x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, dephase, proj, Matrix.diagonal_apply, Matrix.of_apply,
        Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Complex.ofReal_sum]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hre : star (x i) * (v i * star (v i) * x i) =
            (star (v i) * x i) * star (star (v i) * x i) := by
          simp only [star_mul', star_star]; ring
        rw [hre, Complex.star_def, Complex.mul_conj']
        norm_cast
      · intro i _ hi
        have hvi : v i = 0 := by simpa [S] using hi
        simp [hvi]
    have hq2 : star x ⬝ᵥ (proj v) *ᵥ x =
        ((‖∑ i ∈ S, star (v i) * x i‖ ^ 2 : ℝ) : ℂ) := by
      let z : ℂ := ∑ j, star (v j) * x j
      have hmul : star x ⬝ᵥ (proj v) *ᵥ x = z * star z := by
        simp only [z, dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hsum_eq : z = ∑ j ∈ S, star (v j) * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        have hvj : v j = 0 := by simpa [S] using hj
        simp [hvj]
      rw [hmul, hsum_eq, Complex.star_def, Complex.mul_conj']
      norm_cast
    have hlin : star x ⬝ᵥ ((coherenceRankVec v : ℂ) • dephase (proj v) - proj v) *ᵥ x =
        (((S.card : ℝ) * ∑ i ∈ S, ‖star (v i) * x i‖ ^ 2 -
          ‖∑ i ∈ S, star (v i) * x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hq1, hq2, hcard]
      push_cast
      ring
    rw [hlin, ← Complex.ofReal_zero, Complex.real_le_real]
    have hcs1 : ‖∑ i ∈ S, star (v i) * x i‖ ^ 2 ≤ (∑ i ∈ S, ‖star (v i) * x i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2
    have hcs2 : (∑ i ∈ S, ‖star (v i) * x i‖) ^ 2 ≤
        (S.card : ℝ) * ∑ i ∈ S, ‖star (v i) * x i‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    linarith

private lemma isChannel_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β]
    {Λ : QAlgorithms.Superop β γ} {Φ : QAlgorithms.Superop α β}
    (hΛ : QAlgorithms.IsChannel Λ) (hΦ : QAlgorithms.IsChannel Φ) :
    QAlgorithms.IsChannel (Λ ∘ Φ) := by
  obtain ⟨m₁, E, hEk, hEa⟩ := hΛ
  obtain ⟨m₂, F, hFk, hFa⟩ := hΦ
  let e := (Fintype.equivFin (Fin m₁ × Fin m₂)).symm
  let G : Fin m₁ × Fin m₂ → Matrix γ α ℂ := fun p => E p.1 * F p.2
  refine ⟨Fintype.card (Fin m₁ × Fin m₂), fun k => G (e k), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [Equiv.sum_comp e (fun p => (G p)ᴴ * G p), Fintype.sum_prod_type]
    have h1 : ∑ i : Fin m₁, ∑ j : Fin m₂, (E i * F j)ᴴ * (E i * F j) =
        ∑ j : Fin m₂, (F j)ᴴ * (∑ i : Fin m₁, (E i)ᴴ * E i) * F j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    rw [show (∑ i : Fin m₁, ∑ j : Fin m₂, (G (i, j))ᴴ * G (i, j)) =
        ∑ i : Fin m₁, ∑ j : Fin m₂, (E i * F j)ᴴ * (E i * F j) from rfl, h1]
    unfold QAlgorithms.IsKrausFamily at hEk hFk
    simp_rw [hEk, Matrix.mul_one]
    exact hFk
  · intro X
    simp only [Function.comp_apply, hEa, hFa]
    unfold QAlgorithms.krausApply
    rw [Equiv.sum_comp e (fun p => G p * X * (G p)ᴴ), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma isDIO_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {Λ : QAlgorithms.Superop β γ} {Φ : QAlgorithms.Superop α β}
    (hΛ : IsDIO Λ) (hΦ : IsDIO Φ) :
    IsDIO (Λ ∘ Φ) := by
  refine ⟨isChannel_comp hΛ.1 hΦ.1, fun X => ?_⟩
  simp only [Function.comp_apply, hΦ.2, hΛ.2]

private lemma coherenceRankVec_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) {τ : ι → ℂ} (hτ : IsUnitVec τ)
    (hpsd : ((r : ℂ) • dephase (proj τ) - proj τ).PosSemidef) :
    coherenceRankVec τ ≤ r := by
  let S := Finset.univ.filter fun i => τ i ≠ 0
  have hcard : coherenceRankVec τ = S.card := coherenceRankVec_eq_card τ
  have hpos : 0 < S.card := by
    rw [← hcard]; exact coherenceRankVec_pos_of_unit hτ
  let x : ι → ℂ := fun i => if τ i = 0 then 0 else (star (τ i))⁻¹
  have hx1 : ∀ i, star (x i) * τ i = if τ i = 0 then 0 else 1 := by
    intro i
    by_cases h : τ i = 0
    · simp [x, h]
    · simp only [x, h, ↓reduceIte, star_inv₀, star_star]
      exact inv_mul_cancel₀ h
  have hx2 : ∀ i, star (τ i) * x i = if τ i = 0 then 0 else 1 := by
    intro i
    by_cases h : τ i = 0
    · simp [x, h]
    · simp only [x, h, ↓reduceIte]
      exact mul_inv_cancel₀ (star_ne_zero.mpr h)
  have hq1 : star x ⬝ᵥ dephase (proj τ) *ᵥ x = (S.card : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, dephase, proj, Matrix.diagonal_apply, Matrix.of_apply,
      Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hterm : ∀ i, star (x i) * (τ i * star (τ i) * x i) = if τ i = 0 then 0 else 1 := by
      intro i
      have : star (x i) * (τ i * star (τ i) * x i) = (star (x i) * τ i) * (star (τ i) * x i) := by
        ring
      rw [this, hx1, hx2]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hq2 : star x ⬝ᵥ (proj τ) *ᵥ x = (S.card : ℂ) * (S.card : ℂ) := by
    have hmul : star x ⬝ᵥ (proj τ) *ᵥ x =
        (∑ i, star (x i) * τ i) * (∑ j, star (τ j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsum1 : ∑ i, star (x i) * τ i = (S.card : ℂ) := by
      simp_rw [hx1]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ j, star (τ j) * x j = (S.card : ℂ) := by
      simp_rw [hx2]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hmul, hsum1, hsum2]
  have hnn : 0 ≤ star x ⬝ᵥ ((r : ℂ) • dephase (proj τ) - proj τ) *ᵥ x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hq1, hq2] at hnn
  have hreal : (0 : ℝ) ≤ (r : ℝ) * (S.card : ℝ) - (S.card : ℝ) * (S.card : ℝ) := by
    rw [← Complex.real_le_real]
    simpa using hnn
  have hle_real : (S.card : ℝ) ≤ (r : ℝ) := by
    have hpos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
    nlinarith
  rw [hcard]
  exact_mod_cast hle_real

theorem solution (d d' : ℕ) (Λ : QAlgorithms.Superop (Fin d) (Fin d')) (hΛ : IsDIO Λ)
    (ψ : Fin d → ℂ) (τ : Fin d' → ℂ) (hψ : IsUnitVec ψ) (hτ : IsUnitVec τ)
    (hmap : Λ (proj ψ) = proj τ) :
    coherenceRankVec τ ≤ coherenceRankVec ψ := by
  let r := coherenceRankVec ψ
  have hΦ_ex : ∃ Φ : QAlgorithms.Superop (Fin r) (Fin d), IsDIO Φ ∧ Φ (maxCoh r) = proj ψ :=
    (SchmidtNonAdd.proposition_1 r d (proj ψ) (isDensityMatrix_proj hψ)).mpr
      (r_dephase_proj_sub_proj_posSemidef ψ)
  obtain ⟨Φ, hΦ_DIO, hΦ_map⟩ := hΦ_ex
  have hcomp_ex : ∃ Γ : QAlgorithms.Superop (Fin r) (Fin d'), IsDIO Γ ∧ Γ (maxCoh r) = proj τ :=
    ⟨Λ ∘ Φ, isDIO_comp hΛ hΦ_DIO, by simp [Function.comp_apply, hΦ_map, hmap]⟩
  have hpsd : ((r : ℂ) • dephase (proj τ) - proj τ).PosSemidef :=
    (SchmidtNonAdd.proposition_1 r d' (proj τ) (isDensityMatrix_proj hτ)).mp hcomp_ex
  exact coherenceRankVec_le_of_posSemidef r hτ hpsd
