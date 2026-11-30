-- Prove2me | solution 1 for LateralTheory.Fin.FinSub.finite_subrepresentation_etale_charpoly_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:57:24.477364+00:00
-- url     : https://prove2.me/submissions/0cfb6be8-3021-4e86-9470-f93f14252afe

import Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf
import Definitions.hex_8b.hex_a4.Def_Development_EtaleCohomology_DivisorCycles_FinFinSub
import Theorems.hex_a0.hex_dc.Thm_LateralTheory_DivDb_FiniteSubrepresentation_FinSub_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinSub
namespace LateralTheory.Fin.FinSub
theorem _root_.solution : LateralTheory.DivDb.FinSub := by
  apply LateralTheory.DivDb.FiniteSubrepresentation.FinSub_of
end LateralTheory.Fin.FinSub
