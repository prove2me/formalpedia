-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.minor_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:29.007853+00:00
-- url     : https://prove2.me/submissions/d7779c89-cbc8-4753-bbf9-ace440ae5f24

import Definitions.hex_08.hex_c1.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_UnitColsZero
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Theorems.hex_eb.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Ent_UnitColumnMinors_minor_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open UnitColumnMinors
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution : MinorZero := fun A _ r n s hs I hI => minor_zero A r n s hs I hI
end Formalism.L2.PairingIndexBounds.Ent
