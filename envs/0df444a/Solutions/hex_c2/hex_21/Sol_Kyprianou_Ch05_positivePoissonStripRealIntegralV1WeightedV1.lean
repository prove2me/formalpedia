-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripRealIntegralV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:46.729125+00:00
-- url     : https://prove2.me/submissions/4c140d27-0e01-44b8-824e-f41faa297a76

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    (mu : Measure (ℝ × E)) (s t : ℝ) :
    (∫ z, (Ioc s t ×ˢ ({y : E | 0 < q y})).indicator (fun z : ℝ × E => q z.2) z ∂mu) =
      (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}), ENNReal.ofReal (q z.2) ∂mu).toReal := by
  classical
  let R := Ioc s t ×ˢ ({y : E | 0 < q y})
  have hR : MeasurableSet R := measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq)
  let g : ℝ × E → ℝ := R.indicator (fun z : ℝ × E => q z.2)
  have hg : Measurable g := (hq.comp measurable_snd).indicator hR
  have hn (z : ℝ × E) : 0 ≤ g z := by
    by_cases hz : z ∈ R
    · exact (show 0 < q z.2 from hz.2).le.trans_eq (by simp [g,hz])
    · simp [g,hz]
  change (∫ z, g z ∂mu) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hR]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ R <;> simp [g,Set.indicator,hz]
