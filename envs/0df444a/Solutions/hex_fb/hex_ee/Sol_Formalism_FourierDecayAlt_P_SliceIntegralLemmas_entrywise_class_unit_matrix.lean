-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.entrywise_class_unit_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:12.665626+00:00
-- url     : https://prove2.me/submissions/b0820b41-68b6-4bda-bae6-f96f7d0442a8

import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Theorems.hex_95.hex_79.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_pg_zero
import Theorems.hex_3d.hex_ff.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_pg_one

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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (a : S) (i j : Fin 2) : EntrywiseClass μ ℓ (Wd.eU a i j : Wd.SlopeTestRemainingChoices S (Q.Pr (V1 E))) := fun x y => by
  unfold Wd.eU
  rw [Matrix.of_apply]
  split_ifs
  · exact pg_one
  · exact pg_zero
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
