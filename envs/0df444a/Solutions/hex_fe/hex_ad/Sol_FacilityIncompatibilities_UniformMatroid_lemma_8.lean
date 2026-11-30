-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:19:09.237386+00:00
-- url     : https://prove2.me/submissions/fb5a724e-f410-416c-bb31-40d29b2d2033

import Mathlib
import Definitions.hex_30.hex_6c.Def_FacilityIncompatibilities_UniformMatroid_Model

open scoped ENNReal
open MeasureTheory
open FacilityIncompatibilities.UniformMatroid

namespace MS1L8

/-- A maximum-weight independent set `T` has nonnegative weights and spans every positive
upper level set of `z`. -/
theorem opt_props {C : Type*} [Fintype C] [DecidableEq C] (M : Matroid C) (z : C → ℝ)
    (T : Finset C) (hT : M.Indep (T : Set C))
    (hopt : ∀ T' : Finset C, M.Indep (T' : Set C) → ∑ j ∈ T', z j ≤ ∑ j ∈ T, z j) :
    (∀ j ∈ T, 0 ≤ z j) ∧
    ∀ t : ℝ, 0 < t → M.IsBasis' (↑(T.filter (fun j => t ≤ z j)) : Set C) {j | t ≤ z j} := by
  constructor
  · intro j hj
    by_contra hneg
    push Not at hneg
    have h := hopt (T.erase j) (hT.subset (by simp))
    rw [← Finset.add_sum_erase T z hj] at h
    linarith
  · intro t ht
    set Tt := T.filter (fun j => t ≤ z j) with hTt
    have hTtT : (Tt : Set C) ⊆ T := by intro x hx; simp [hTt] at hx; exact hx.1
    have hTtI : M.Indep (Tt : Set C) := hT.subset hTtT
    rw [Matroid.isBasis'_iff_isBasis_inter_ground]
    apply hTtI.isBasis_of_subset_of_subset_closure
    · intro x hx
      refine ⟨?_, hTtI.subset_ground hx⟩
      simp [hTt] at hx; exact hx.2
    · intro x hx
      obtain ⟨hxz, hxE⟩ := hx
      simp only [Set.mem_setOf_eq] at hxz
      by_contra hxcl
      have hxTt : x ∉ (Tt : Set C) := fun h => hxcl (M.subset_closure _ hTtI.subset_ground h)
      have hxT : x ∉ T := by
        intro h; apply hxTt; simp [hTt, h, hxz]
      by_cases hcl : x ∈ M.closure T
      · have hC := hT.fundCircuit_isCircuit hcl (by simpa using hxT)
        have hxC := hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x T)
        have hnot : ¬ (M.fundCircuit x T \ {x} ⊆ (Tt : Set C)) := by
          intro hsub
          exact hxcl (M.closure_subset_closure hsub hxC)
        rw [Set.not_subset] at hnot
        obtain ⟨y, hyC, hyTt⟩ := hnot
        have hyx : y ≠ x := by intro h; exact hyC.2 h
        have hyT : y ∈ T := by
          have := M.fundCircuit_subset_insert x T hyC.1
          rcases this with h | h
          · exact absurd h hyx
          · exact h
        have hyz : z y < t := by
          by_contra h; push Not at h; apply hyTt; simp [hTt, hyT, h]
        have hind := (hT.mem_fundCircuit_iff hcl (by simpa using hxT)).1 hyC.1
        have hset : ((insert x (T.erase y) : Finset C) : Set C) = insert x (T : Set C) \ {y} := by
          rw [Finset.coe_insert, Finset.coe_erase, Set.insert_diff_singleton_comm hyx.symm]
        have h := hopt (insert x (T.erase y)) (by rw [hset]; exact hind)
        rw [Finset.sum_insert (by simp [hxT]), ← Finset.add_sum_erase T z hyT] at h
        linarith
      · have hind : M.Indep (insert x (T : Set C)) :=
          (hT.insert_indep_iff_of_notMem (by simpa using hxT)).2 ⟨hxE, hcl⟩
        have h := hopt (insert x T) (by rw [Finset.coe_insert]; exact hind)
        rw [Finset.sum_insert hxT] at h
        linarith

theorem main {C : Type*} [Fintype C] (M : Matroid C) (z : C → ℝ) :
    ENNReal.ofReal (matroidMaxWeight M z) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ((M.eRk {j | t ≤ z j} : ℕ∞) : ℝ≥0∞) := by
  classical
  let w : {T : Finset C // M.Indep (T : Set C)} → ℝ := fun T => ∑ j ∈ T.1, z j
  haveI : Nonempty {T : Finset C // M.Indep (T : Set C)} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨⟨T, hT⟩, hTeq⟩ := exists_eq_ciSup_of_finite (f := w)
  have hbdd : BddAbove (Set.range w) := (Set.finite_range w).bddAbove
  have hopt : ∀ T' : Finset C, M.Indep (T' : Set C) → ∑ j ∈ T', z j ≤ ∑ j ∈ T, z j := by
    intro T' hT'
    have := le_ciSup hbdd ⟨T', hT'⟩
    simp only [w] at this hTeq
    rw [hTeq]; exact this
  have hmw : matroidMaxWeight M z = ∑ j ∈ T, z j := by
    unfold matroidMaxWeight; rw [← hTeq]
  obtain ⟨hnn, hbasis⟩ := opt_props M z T hT hopt
  rw [hmw]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ((M.eRk {j | t ≤ z j} : ℕ∞) : ℝ≥0∞) =
      ∑ j ∈ T, (Set.Iic (z j)).indicator (1 : ℝ → ℝ≥0∞) t := by
    intro t ht
    rw [← (hbasis t ht).encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    rw [Finset.sum_boole]
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_finsetSum _ (fun j _ => measurable_one.indicator measurableSet_Iic)]
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  apply Finset.sum_congr rfl
  intro j hj
  rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Set.Iic_inter_Ioi, Real.volume_Ioc, sub_zero]

end MS1L8

theorem solution {C : Type*} [Fintype C] (M : Matroid C) (z : C → ℝ) :
    ENNReal.ofReal (matroidMaxWeight M z) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ((M.eRk {j | t ≤ z j} : ℕ∞) : ℝ≥0∞) :=
  MS1L8.main M z
