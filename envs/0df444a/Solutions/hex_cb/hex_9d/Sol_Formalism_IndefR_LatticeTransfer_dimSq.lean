-- Prove2me | solution 1 for Formalism.IndefR.LatticeTransfer.dimSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T10:19:32.51491+00:00
-- url     : https://prove2.me/submissions/37814ea3-4754-4bfe-8a44-ec167afddf80

import Mathlib
import Definitions.hex_77.hex_08.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransferOfFacts
import Definitions.hex_bb.hex_8e.Def_Formalism_LocalToGlobal_IndefiniteReal_TraceOfDiag
import Definitions.hex_1d.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_OpNormAtLeOfPoints
import Definitions.hex_2b.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankIntSelf
import Definitions.hex_ad.hex_96.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_2d.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransferHolds
import Theorems.hex_f8.hex_77.Thm_Formalism_IndefR_LatticeTransfer_dimSq_of
import Theorems.hex_29.hex_f1.Thm_Formalism_IndefR_LatticeTransfer_schur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer
namespace Formalism.IndefR.LatticeTransfer
theorem _root_.solution : DimSq := dimSq_of schur
end Formalism.IndefR.LatticeTransfer
