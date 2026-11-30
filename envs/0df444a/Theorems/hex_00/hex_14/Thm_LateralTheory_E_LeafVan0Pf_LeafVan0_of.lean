-- Prove2me | Theorems.hex_00.hex_14.Thm_LateralTheory_E_LeafVan0Pf_LeafVan0_of
-- name    : LateralTheory.E.LeafVan0Pf.LeafVan0_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:51:24.529523+00:00
-- url     : https://prove2.me/theorems/00143449-99b5-5788-b86f-5a0ad8f6615f
-- title:
--   Leaf Van0 Pf: Leaf Van0 of
-- statement:
--   The Leaf Van0 Pf construction uses the Leaf Van0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanStalk.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanStalk.lean#L28-L45

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVan0Pf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafVan0Pf.LeafVan0_of (hS : LeafVanStalk) (hW : LeafVanW) (hV : LeafVanV) : LeafVan0 := by sorry
