-- Prove2me | Theorems.hex_1e.hex_e2.Thm_LateralTheory_E_LeafConsPfC_LeafCons_of
-- name    : LateralTheory.E.LeafConsPfC.LeafCons_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:36.83408+00:00
-- url     : https://prove2.me/theorems/1ee2b7e6-b76a-5d53-be39-74e4269c6d1e
-- title:
--   Leaf Cons Pf C: Leaf Cons of
-- statement:
--   The Leaf Cons Pf C construction uses the Leaf Cons of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfC.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfC.lean#L5-L6

import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
import Definitions.hex_28.hex_2b.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfC
import Theorems.hex_28.hex_d7.Thm_LateralTheory_E_LeafConsPf_LeafCons_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfC

theorem LateralTheory.E.LeafConsPfC.LeafCons_of (hL : LateralTheory.E.LeafConsPf.LeafLoc) : LateralTheory.E.EtaleTopologySheaves.LeafCons := by sorry
