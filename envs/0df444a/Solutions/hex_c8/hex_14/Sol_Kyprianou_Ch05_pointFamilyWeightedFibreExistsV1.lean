-- Prove2me | solution 1 for Kyprianou.Ch05.pointFamilyWeightedFibreExistsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:57.521683+00:00
-- url     : https://prove2.me/submissions/87659995-c501-4ebd-9ab8-24c2ee60594b

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {Omega E : Type} [MeasurableSpace E] (K : ℕ → Omega → ℕ) (Z : ℕ → ℕ → Omega → ℝ × E)
    (q : E → ℝ) (hq : Measurable q)
    (w : Omega) (t : ℝ)
    (hpos : 0 < (∫⁻ z in {t} ×ˢ {y : E | 0 < q y}, ENNReal.ofReal (q z.2)
      ∂(poissonRandomMeasure K Z w)).toReal) :
    ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = t ∧ 0 < q (Z i.1 i.2 w).2 := by
  classical
  by_contra! h
  let S := {t} ×ˢ {y : E | 0 < q y}
  have hS : MeasurableSet S := (measurableSet_singleton _).prod (measurableSet_lt measurable_const hq)
  let g : ℝ × E → ENNReal := S.indicator (fun z => ENNReal.ofReal (q z.2))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (hq.comp measurable_snd)).indicator hS
  have he : (∫⁻ z in S, ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) = 0 := by
    rw [← lintegral_indicator hS,pointFamilyPairLIntegralV1 K Z w g hg,ENNReal.tsum_eq_zero]
    intro i
    by_cases hi : i.2 < K i.1 w
    · rw [if_pos hi]
      apply Set.indicator_of_notMem
      intro hm
      exact (not_lt_of_ge (h i hi hm.1)) hm.2
    · exact if_neg hi
  change 0 < (∫⁻ z in S, ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal at hpos
  rw [he,ENNReal.toReal_zero] at hpos
  exact (lt_irrefl 0) hpos
