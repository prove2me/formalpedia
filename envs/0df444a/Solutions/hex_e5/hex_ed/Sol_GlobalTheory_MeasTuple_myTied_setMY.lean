-- Prove2me | solution 1 for GlobalTheory.MeasTuple.myTied_setMY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:33.847678+00:00
-- url     : https://prove2.me/submissions/e5296e0d-c3ca-4c0c-a1ac-b3b81918ffea

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.MeasTuple
variable {D : D7}
namespace GlobalTheory.MeasTuple
theorem _root_.solution (X : ThetaX D) (Z : DivX D) : ThetaDivisorCompatibility (setMY X Z) Z := fun _ _ _ => rfl
end GlobalTheory.MeasTuple
