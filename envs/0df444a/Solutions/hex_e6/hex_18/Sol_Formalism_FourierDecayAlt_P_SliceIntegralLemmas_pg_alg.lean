-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.pg_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:21.55726+00:00
-- url     : https://prove2.me/submissions/8777e30a-1c37-4aea-ad16-de9edded3231

import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Theorems.hex_3f.hex_3c.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_ok_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (c : ℂ) : PG μ ℓ (algebraMap ℂ (Q.Pr (V1 E)) c) := ⟨ok_alg c, ok_alg (conj c)⟩
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
