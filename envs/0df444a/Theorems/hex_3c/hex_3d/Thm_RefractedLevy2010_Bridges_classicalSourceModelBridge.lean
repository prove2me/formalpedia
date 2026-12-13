-- Prove2me | Theorems.hex_3c.hex_3d.Thm_RefractedLevy2010_Bridges_classicalSourceModelBridge
-- name    : RefractedLevy2010.Bridges.classicalSourceModelBridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:27:33.640061+00:00
-- url     : https://prove2.me/theorems/3c3da966-a469-58f2-ad80-8dd2f7a56e84
-- title:
--   Classical scale law on a canonical small-universe path model
-- statement:
--   Transport the original full paths into a canonical process. Its source scale family agrees at the exact discount with the supplied original scale function.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalSourceModelBridge {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∃ (S : Type) (mS : MeasurableSpace S), letI : MeasurableSpace S := mS
      ∃ (Q : Measure S) (hQprob : IsProbabilityMeasure Q), letI := hQprob
        ∃ (D : SpectrallyNegativeModel S Q) (ψ : ℝ → ℝ) (J : Ω → S) (A : ℝ → ℝ → ℝ),
          Measurable J ∧ Q = Measure.map J P ∧ (∀ t ω, D.X t (J ω) = X.X t ω) ∧
          Measurable (Function.uncurry D.X) ∧
          (∀ w t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t) ∧
          IsLaplaceExponent (SpectrallyNegativeModel.toData Q D) ψ ∧ HasSourceScaleFamily ψ A ∧ A q = W  := by sorry
