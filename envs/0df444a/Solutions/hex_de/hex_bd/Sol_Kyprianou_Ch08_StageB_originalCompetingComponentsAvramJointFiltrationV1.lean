-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.originalCompetingComponentsAvramJointFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:28.494319+00:00
-- url     : https://prove2.me/submissions/a3abfbcf-28ea-455e-bcbd-cb2ce7a039a1

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d5.hex_a7.Thm_Kyprianou_Ch08_StageB_avramIndependentComponentsJointFiltrationV1
import Theorems.hex_51.hex_b9.Thm_Kyprianou_Ch08_StageB_originalSpectrallyNegativeComponentAvramRepresentativeV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (T : Fin n → LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D T)
    (hI : iIndepFun (fun i w t => C.component i t w) P) :
    ∃ F : Filtration ℝ≥0 mΩ,
      ∃ B : Fin n → AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ i t, (B i).X t w = C.component i t w) ∧
        ∀ i, (B i).ν = (T i).levyMeasure ∧ (B i).c = (T i).drift ∧
          (B i).σ^2 = ((T i).gaussianVariance : ℝ) := by
  choose G A hAe hν hc hσ using
    (fun i => originalSpectrallyNegativeComponentAvramRepresentativeV1 P (C.component i) (T i)
      (hC.2.1 i).1 (hC.2.1 i).2.1 (hC.2.1 i).2.2)
  have hI' : iIndepFun (fun i w t => (A i).X t w) P := by
    apply hI.congr
    intro i
    filter_upwards [hAe i] with w hw
    exact (funext hw).symm
  obtain ⟨F,B,hB⟩ := avramIndependentComponentsJointFiltrationV1 P G A hI'
  refine ⟨F,B,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hAe] with w hw
    intro i t
    rw [(hB i).1]
    exact hw i t
  · intro i
    obtain ⟨_,hBν,hBc,hBσ⟩ := hB i
    simp only [hBν,hBc,hBσ,hν i,hc i,hσ i,and_self]
