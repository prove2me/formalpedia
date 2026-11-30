-- Prove2me | Theorems.hex_28.hex_d7.Thm_LateralTheory_E_LeafConsPf_LeafCons_of
-- name    : LateralTheory.E.LeafConsPf.LeafCons_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:28.554586+00:00
-- url     : https://prove2.me/theorems/28d7cb2e-eff4-57f1-9a53-164fafa58638
-- title:
--   Leaf Cons Pf: Leaf Cons of
-- statement:
--   The Leaf Cons Pf construction uses the Leaf Cons of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPf.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPf.lean#L32-L37

import Definitions.hex_da.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepCut
import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves

theorem LateralTheory.E.LeafConsPf.LeafCons_of (hL : LeafLoc) (hG : LeafGlob) : LateralTheory.E.EtaleTopologySheaves.LeafCons := by sorry
