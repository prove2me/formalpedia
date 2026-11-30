-- Prove2me | Theorems.hex_33.hex_1e.Thm_LateralTheory_E_LeafGhostRelCut_LeafTrunc_of
-- name    : LateralTheory.E.LeafGhostRelCut.LeafTrunc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:00.250298+00:00
-- url     : https://prove2.me/theorems/331eaa5d-208b-4783-8b6d-7613d6883530
-- title:
--   Leaf Ghost Rel Cut: Leaf Trunc of
-- statement:
--   The Leaf Ghost Rel Cut construction uses the Leaf Trunc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L77-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L77-L123

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
open LateralTheory.E.LeafTruncPf

theorem LateralTheory.E.LeafGhostRelCut.LeafTrunc_of : LateralTheory.E.LeafGhostRelCut.LeafTrunc := by sorry
