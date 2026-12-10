-- Prove2me | solution 1 for GlobalTheory.T.nonempty_smoothLiftAffineThickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:18:37.746518+00:00
-- url     : https://prove2.me/submissions/ea07b384-793a-4973-8eb1-7281c540226a

import Mathlib
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySmoothLiftAffineThickenings
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_e2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySmoothLiftAffineThickeningsStatement
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Reg_MChart_nonempty_lift
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_SmoothLift_LiftEx_nonempty_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : Data, Nonempty (Lift D) := by
  first | exact @GlobalTheory.SmoothLift.LiftEx.nonempty_lift | exact GlobalTheory.SmoothLift.LiftEx.nonempty_lift | (intros; apply GlobalTheory.SmoothLift.LiftEx.nonempty_lift <;> assumption)
end _root_.GlobalTheory.T
