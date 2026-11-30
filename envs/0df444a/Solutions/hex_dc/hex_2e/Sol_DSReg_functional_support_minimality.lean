-- Prove2me | solution 1 for DSReg.functional_support_minimality
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:14:10.542066+00:00
-- url     : https://prove2.me/submissions/2d03dba8-f1ac-4b43-b285-def3062a2b8b

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (g : (Fin d → ℝ) → Fin p → ℝ)
    (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z) (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (hsd : StructuralDiversity (footprint μ (depJac g)))
    (hfnc : FunctionalNoCancellation μ (depJac g))
    (U : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmin : ∀ U' ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      supportCount μ (fun z => depJac g z * U) ≤ supportCount μ (fun z => depJac g z * U')) :
    IsSignedPerm U := by
  classical
  let S := footprint μ (depJac g)
  let B := footprint μ (fun z => depJac g z * U)
  have cols (j : Fin d) : B j = ⋃ i ∈ {i : Fin d | U i j ≠ 0}, S i := by
    classical
    have inactive (f : (Fin d → ℝ) → ℝ) : ¬IsActive μ f ↔ ∀ᵐ z ∂μ, f z = 0 := by
      simp only [IsActive, not_lt, nonpos_iff_eq_zero, ae_iff]
    ext r
    let active := activeRow μ (depJac g) r
    let c := fun i : Fin d => if i ∈ active then U i j else 0
    have outside : ∀ᵐ z ∂μ, ∀ i, i ∉ active → depJac g z r i = 0 := by
      apply ae_all_iff.mpr
      intro i
      by_cases hi : i ∈ active
      · exact Filter.Eventually.of_forall (by simp [hi])
      · have hz := (inactive (fun z => depJac g z r i)).mp hi
        filter_upwards [hz] with z hz using fun _ => hz
    have sum_eq : ∀ᵐ z ∂μ, ∑ i, c i * depJac g z r i = (depJac g z * U) r j := by
      filter_upwards [outside] with z hz
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ active
      · simp [c, hi, mul_comm]
      · simp [c, hi, hz i hi]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    change IsActive μ (fun z => (depJac g z * U) r j) ↔ ∃ i, U i j ≠ 0 ∧ i ∈ active
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have hc : ∀ i, c i = 0 := by
        intro i
        by_cases hi : i ∈ active
        · have hu : U i j = 0 := by by_contra hu; exact hn i hu hi
          simp [c, hi, hu]
        · simp [c, hi]
      apply ((inactive _).mpr ?_) h
      filter_upwards [sum_eq] with z hz
      rw [← hz]
      simp [hc]
    · rintro ⟨i, hu, hi⟩
      by_contra hn
      have hz := (inactive _).mp hn
      have hzero := hfnc r c (fun k hk => by simp [c, show k ∉ active from hk]) (by filter_upwards [sum_eq, hz] with z h1 h2 using h1.trans h2) i
      exact hu (by simpa [c, hi] using hzero)
  have sub (i j) (h : U i j ≠ 0) : S i ⊆ B j := by
    rw [cols]
    exact Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset h (by rfl))
  have count (D : (Fin d → ℝ) → Matrix (Fin p) (Fin d) ℝ) :
      supportCount μ D = ∑ i, (footprint μ D i).ncard := by
    unfold supportCount footprint aeSupport
    simp only [Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type_right]
  have bound : ∑ j, (B j).ncard ≤ ∑ i, (S i).ncard := by
    simpa [B, S, count] using hmin 1 (Submonoid.one_mem _)
  have row (i : Fin d) : ∑ j, U i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) i) i
  have col (j : Fin d) : ∑ i, U i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) j) j
  let a := fun i j => U i j ^ 2 * ((B j).ncard - ((S i).ncard : ℝ))
  have nonneg (i j) : 0 ≤ a i j := by
    by_cases h : U i j = 0
    · simp [a, h]
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Set.ncard_le_ncard (sub i j h)))
  have total : ∑ i, ∑ j, a i j ≤ 0 := by
    simp only [a, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => U i j ^ 2 * ((B j).ncard : ℝ))]
    simp only [← Finset.sum_mul, col, row, one_mul, sub_nonpos]
    exact_mod_cast bound
  have equal (i j) (h : U i j ≠ 0) : S i = B j := by
    have ha : a i j ≤ 0 := calc
      _ ≤ ∑ k, a i k := Finset.single_le_sum (fun k _ => nonneg i k) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ k, a l k := Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => nonneg l k) (Finset.mem_univ i)
      _ ≤ 0 := total
    have hh : ((B j).ncard : ℝ) - (S i).ncard ≤ 0 := by
      by_contra! hp
      exact (not_lt_of_ge ha) (mul_pos (sq_pos_of_ne_zero h) hp)
    apply Set.eq_of_subset_of_ncard_le (sub i j h)
    exact_mod_cast sub_nonpos.mp hh
  have unique (i k j) (hi : U i j ≠ 0) (hk : U k j ≠ 0) : i = k := by
    by_contra ne
    exact hsd i k ne ((equal i j hi).trans (equal k j hk).symm)
  have ex (i : Fin d) : ∃ j, U i j ≠ 0 := by
    by_contra! hz
    simpa [hz] using row i
  choose f hf using ex
  have inj : Function.Injective f := fun i k e => unique i k (f k) (e ▸ hf i) (hf k)
  let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  have off (i j) (ne : j ≠ σ i) : U i j = 0 := by
    by_contra h
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact ne (congrArg σ (unique i k _ h (hf k)).symm)
  refine ⟨σ, fun i => U i (σ i), ?_, fun i j => ?_⟩
  · intro i
    have hs : ∑ j, U i j ^ 2 = U i (σ i) ^ 2 := Finset.sum_eq_single _ (fun j _ ne => by simp [off i j ne]) (by simp)
    have hv := (hs.symm.trans (row i))
    exact sq_eq_one_iff.mp hv
  · split_ifs with he
    · rw [he]
    · exact off i j he

end DSReg
