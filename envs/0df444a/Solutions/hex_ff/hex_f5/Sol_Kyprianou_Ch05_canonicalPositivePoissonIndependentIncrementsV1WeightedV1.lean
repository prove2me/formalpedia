-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalPositivePoissonIndependentIncrementsV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:39:14.765564+00:00
-- url     : https://prove2.me/submissions/d3333031-75ab-4f6b-a9e2-9f6b138d4037

import Mathlib
import Theorems.hex_87.hex_6c.Thm_ProbabilityTheory_iIndep_prmEvalSigma
import Theorems.hex_89.hex_42.Thm_Kyprianou_Ch05_pointFamilyRegionLintegralMeasurableV1
import Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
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
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) :
    HasIndependentIncrements (fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal) Q := by
  intro n t ht
  let R (i : Fin n) := Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ ({y : E | 0 < q y})
  have hp : Pairwise (fun i j : Fin n => Disjoint (R i) (R j)) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · have hh : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) := by
        exact_mod_cast ht (Fin.succ_le_castSucc_iff.mpr h)
      exact (not_lt_of_ge (hi.1.2.trans hh)) hj.1.1
    · have hh : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) := by
        exact_mod_cast ht (Fin.succ_le_castSucc_iff.mpr h)
      exact (not_lt_of_ge (hj.1.2.trans hh)) hi.1.1
  let G (i : Fin n) (w : Lambda) := d*((t i.succ : ℝ)-(t i.castSucc : ℝ)) +
    (∫⁻ z in R i, ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hi : iIndepFun G Q := by
    apply (iIndepFun_iff_iIndep (fun _ : Fin n => (inferInstance : MeasurableSpace ℝ)) _ Q).2
    refine iIndep_of_iIndep_of_le (ProbabilityTheory.iIndep_prmEvalSigma hd hp) ?_
    intro i
    have hm := pointFamilyRegionLintegralMeasurableV1 ((volume : Measure ℝ).prod Pi)
      K Z (R i) (measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq))
      (fun z => ENNReal.ofReal (q z.2)) (ENNReal.measurable_ofReal.comp (hq.comp measurable_snd))
    exact ((ENNReal.measurable_toReal.comp hm).const_add _).comap_le
  apply hi.congr
  intro i
  filter_upwards [positivePoissonPathIncrementStripV1WeightedV1 q hq Q Pi K Z hd hint d] with w hw
  exact (hw (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))).symm
