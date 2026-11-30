-- Prove2me | solution 1 for Kyprianou.Ch04.prmFiniteSimpleWindowAtomsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:43:46.185059+00:00
-- url     : https://prove2.me/submissions/a9f7efe8-304c-437f-a921-cbe3a7c352e6

import Theorems.hex_10.hex_61.Thm_Kyprianou_Ch04_exercise45PRMUnitWindowV1
import Theorems.hex_f8.hex_79.Thm_Kyprianou_Ch04_exercise45AtomicWindowRestrictV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Set Filter LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false
/-- A finite-intensity Poisson window is almost surely a finite set of unit atoms with distinct times. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hf : ν B < ⊤) (H : NNReal) :
    ∀ᵐ w ∂P, ∃ F : Finset (ℝ × ℝ),
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p ∈ F, p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ B) ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt H
  let R := Ioc (0:ℝ) (H:ℝ) ×ˢ B
  have hR : MeasurableSet R := measurableSet_Ioc.prod hB
  have hsub : R ⊆ Ioc (0:ℝ) (K:ℝ) ×ˢ B :=
    Set.prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast hK.le)) subset_rfl
  filter_upwards [Kyprianou.Ch04.exercise45PRMUnitWindowV1 P ν N B hB hf K]
    with w hw
  obtain ⟨F,hF,hm,hinj⟩ := hw
  let G := F.filter (fun p => p ∈ R)
  have hEq := Kyprianou.Ch04.exercise45AtomicWindowRestrictV1 _ F hF R hR
  rw [Measure.restrict_restrict hR,inter_eq_left.mpr hsub] at hEq
  have hEq' : (N.N w).restrict R = ∑ p ∈ G, Measure.dirac p := by
    rw [hEq]
    apply Finset.sum_congr
    · ext p
      simp only [G,Finset.mem_filter]
    · intro p hp
      rfl
  refine ⟨G,hEq',?_,?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp q hq heq
    exact hinj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 heq
