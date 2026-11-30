-- Prove2me | solution 1 for DSReg.support_criterion_global_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:18:57.235455+00:00
-- url     : https://prove2.me/submissions/255f6031-025d-49cc-b0c3-417d781875a1

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (g : (Fin d → ℝ) → Fin p → ℝ)
    (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z) (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (hfnc : FunctionalNoCancellation μ (depJac g)) :
    (∀ U ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      sStar μ (depJac g) ≤ supportCount μ (fun z => depJac g z * U)) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ, IsSignedPerm P →
      supportCount μ (fun z => depJac g z * P) = sStar μ (depJac g)) ∧
    (∀ i j : Fin d, i ≠ j → footprint μ (depJac g) i = footprint μ (depJac g) j →
      ∃ U ∈ Matrix.orthogonalGroup (Fin d) ℝ, ¬ IsSignedPerm U ∧
        supportCount μ (fun z => depJac g z * U) = sStar μ (depJac g)) := by
  classical
  have count (D : (Fin d → ℝ) → Matrix (Fin p) (Fin d) ℝ) :
      supportCount μ D = ∑ i, (footprint μ D i).ncard := by
    unfold supportCount footprint aeSupport
    simp only [Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type_right]
  let S := footprint μ (depJac g)
  have mix (U : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
      footprint μ (fun z => depJac g z * U) j = ⋃ i ∈ {i : Fin d | U i j ≠ 0}, S i := by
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
  constructor
  · intro U hU
    let B := footprint μ (fun z => depJac g z * U)
    have row (i : Fin d) : ∑ j, U i j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hU) i) i
    have col (j : Fin d) : ∑ i, U i j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hU) j) j
    let a := fun i j => U i j ^ 2 * ((B j).ncard - ((S i).ncard : ℝ))
    have nonneg (i j) : 0 ≤ a i j := by
      by_cases h : U i j = 0
      · simp [a, h]
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Set.ncard_le_ncard (show S i ⊆ B j by rw [show B j = _ from mix U j]; exact Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset h (by rfl)))))
    have total := Finset.sum_nonneg (s := Finset.univ) fun i _ => Finset.sum_nonneg (s := Finset.univ) fun j _ => nonneg i j
    simp only [a, mul_sub, Finset.sum_sub_distrib] at total
    rw [Finset.sum_comm (f := fun i j => U i j ^ 2 * ((B j).ncard : ℝ))] at total
    simp only [← Finset.sum_mul, col, row, one_mul, sub_nonneg] at total
    rw [count]
    exact_mod_cast total
  constructor
  · rintro P ⟨σ,s,hs,he⟩
    rw [count]
    have eqs (j) : footprint μ (fun z => depJac g z * P) j = S (σ.symm j) := by
      rw [mix]
      ext r
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨i,hn,hr⟩
        have h : j = σ i := by by_contra h; simp [he,h] at hn
        simpa [h] using hr
      · intro hr
        refine ⟨σ.symm j, ?_, hr⟩
        rcases hs (σ.symm j) with h | h <;> simp [he,h]
    simp_rw [eqs]
    exact σ.symm.sum_comp (fun i => (S i).ncard)
  · intro i j hij heq
    let U : Matrix (Fin d) (Fin d) ℝ := fun a b =>
      if a = i then (if b = i then 3/5 else if b = j then 4/5 else 0)
      else if a = j then (if b = i then -4/5 else if b = j then 3/5 else 0)
      else if b = a then 1 else 0
    have eval (a : Fin d) (v : Fin d → ℝ) :
        ∑ k, U a k * v k = if a = i then 3/5 * v i + 4/5 * v j
        else if a = j then -4/5 * v i + 3/5 * v j else v a := by
      by_cases ai : a = i
      · have e (k) : U a k * v k =
            (if k = i then 3/5 * v i else 0) + (if k = j then 4/5 * v j else 0) := by
          by_cases h : k = i <;> by_cases h' : k = j <;> simp_all [U]
        simp_rw [e]
        simp [ai, Finset.sum_add_distrib]
      · by_cases aj : a = j
        · have e (k) : U a k * v k =
              (if k = i then -4/5 * v i else 0) + (if k = j then 3/5 * v j else 0) := by
            by_cases h : k = i <;> by_cases h' : k = j <;> simp_all [U]
          simp_rw [e]
          simp [ai, aj, hij.symm, Finset.sum_add_distrib]
        · simp [U,ai,aj,ite_mul]
    have ort : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext a b
      change ∑ k, U a k * U b k = _
      rw [eval a (U b), Matrix.one_apply]
      by_cases ai : a = i <;> by_cases aj : a = j <;> by_cases bi : b = i <;> by_cases bj : b = j <;> by_cases ab : a = b <;>
        norm_num [U, ai, aj, bi, bj, ab, hij, hij.symm] <;> grind
    refine ⟨U, ort, ?_, ?_⟩
    · rintro ⟨σ,s,hs,e⟩
      have h := e i i
      rcases hs i with h' | h' <;> split_ifs at h <;> norm_num [U,h'] at h
    · rw [count]
      apply Finset.sum_congr rfl
      intro k _
      change (footprint μ (fun z => depJac g z * U) k).ncard = (S k).ncard
      congr 1
      rw [mix]
      ext r
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨l, hl, hr⟩
        have hsupport : l = k ∨ (l = i ∧ k = j) ∨ (l = j ∧ k = i) := by
          dsimp [U] at hl
          split_ifs at hl <;> grind
        rcases hsupport with e | ⟨e,e'⟩ | ⟨e,e'⟩
        · simpa [← e] using hr
        · simpa [S,e,e',heq] using hr
        · simpa [S,e,e',heq] using hr
      · intro hr
        refine ⟨k,?_,hr⟩
        by_cases ki : k = i <;> by_cases kj : k = j <;> norm_num [U,ki,kj,hij,hij.symm]

end DSReg
