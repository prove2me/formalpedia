-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentPositiveMomentFromTripletV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:32:06.912846+00:00
-- url     : https://prove2.me/submissions/69ab76e9-237e-4d45-a01e-44913faeb137

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_5d.hex_38.Thm_Kyprianou_Ch08_StageB_positiveMGFOfSpectrallyNegativeTripletLawV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (hV : AEMeasurable V P) (T : LevyKhintchineTriple)
    (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (σ : ℝ) (hσ : σ^2 = (T.gaussianVariance : ℝ))
    (hChar : ∀ ξ : ℝ, charFun (P.map V) ξ = Complex.exp (Kyprianou.Ch01.levyTripleExponent T ξ))
    (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun w => Real.exp (β*V w)) P ∧
    (∫ w, Real.exp (β*V w) ∂P) =
      Real.exp (tripletLaplace (-T.drift) σ T.levyMeasure β) := by
  haveI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV
  let μ : ProbabilityMeasure ℝ := ⟨P.map V, inferInstance⟩
  have hμ (ξ : ℝ) : charFun (μ : Measure ℝ) ξ =
      Complex.exp (((1 : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ) := by
    change charFun (P.map V) ξ = _
    simpa only [Complex.ofReal_one, one_mul] using hChar ξ
  obtain ⟨hI,hM⟩ := positiveMGFOfSpectrallyNegativeTripletLawV1 T hneg σ hσ 1 μ
    (by simpa only [NNReal.coe_one] using hμ) β hβ
  change Integrable (fun x => Real.exp (β*x)) (P.map V) at hI
  change (∫ x : ℝ, Real.exp (β*x) ∂(P.map V)) = _ at hM
  have hF : Continuous (fun x : ℝ => Real.exp (β*x)) := by fun_prop
  refine ⟨(integrable_map_measure hF.measurable.aestronglyMeasurable hV).mp hI, ?_⟩
  rw [← integral_map hV hF.measurable.aestronglyMeasurable]
  simpa only [NNReal.coe_one, one_mul] using hM
