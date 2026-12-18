-- Prove2me | solution 1 for GlobalTheory.Mem.LiteralAutomorphy.JoinOut.zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T12:00:23.570695+00:00
-- url     : https://prove2.me/submissions/a295cbd4-178c-442c-8080-4178fe38ef07

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_f3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodStatementOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy
namespace GlobalTheory.Mem.LiteralAutomorphy
namespace JoinOut
theorem _root_.solution (J : JoinOut) : GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals.ZetaDenominators := J.2.2.2.1
end JoinOut
end GlobalTheory.Mem.LiteralAutomorphy
