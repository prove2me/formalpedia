-- Prove2me | solution 1 for Formalism.L2.SG.EvalTOntoExt.hFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:45:45.268272+00:00
-- url     : https://prove2.me/submissions/afa0afd2-bf0c-4650-97a4-585986129236

import Mathlib
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Definitions.hex_80.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoExt
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOntoExt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTOntoExt
theorem _root_.solution : rr_FD (X.B.I.muA X.B.μf) (rr_GF X.B.I) X.B.fund := rr_FD_of X.B.I X.B.μf X.B.fund X.B.fund_spec
end Formalism.L2.SG.EvalTOntoExt
