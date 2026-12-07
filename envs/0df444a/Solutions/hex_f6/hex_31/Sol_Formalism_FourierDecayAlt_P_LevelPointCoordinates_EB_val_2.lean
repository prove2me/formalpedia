-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.EB_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:04.879768+00:00
-- url     : https://prove2.me/submissions/b30f1cd4-12d8-4c37-8d0a-6fdb5bb80cb7

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}
theorem solution (hD : IsOpen D) (p q : Fin (2 * r + k + 1)) :
    ((EB (E := E) hD p q : SB E hD) : Module.End ℂ (VS k r 0 D E)) = PBG.E0 hD p q := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
