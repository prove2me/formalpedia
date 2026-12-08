-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.Ux13.continuous_lowW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:24:25.232506+00:00
-- url     : https://prove2.me/submissions/38ea3cb1-161a-4bf4-ab78-286c3f28f0ea

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux13
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
theorem solution {p : ℕ} (σ : Equiv.Perm (Fin p)) : Continuous (lowW σ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lowW; first | fun_prop | continuity | measurability | simp_all | aesop)
