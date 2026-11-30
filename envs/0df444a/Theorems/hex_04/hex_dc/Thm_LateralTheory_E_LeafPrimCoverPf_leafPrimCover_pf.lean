-- Prove2me | Theorems.hex_04.hex_dc.Thm_LateralTheory_E_LeafPrimCoverPf_leafPrimCover_pf
-- name    : LateralTheory.E.LeafPrimCoverPf.leafPrimCover_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:16.816275+00:00
-- url     : https://prove2.me/theorems/04dc0827-c66f-5297-bdf8-54fb82836e8b
-- title:
--   Leaf Prim Cover Pf: leaf Prim Cover pf
-- statement:
--   The Leaf Prim Cover Pf construction uses the leaf Prim Cover pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L64-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L64-L85

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf

theorem LateralTheory.E.LeafPrimCoverPf.leafPrimCover_pf : LateralTheory.E.LeafOneSpecPf.LeafPrimCover := by sorry
