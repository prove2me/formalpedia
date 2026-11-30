-- Prove2me | Theorems.hex_04.hex_c3.Thm_LateralTheory_E_LeafSqPf_LeafSqFree_of
-- name    : LateralTheory.E.LeafSqPf.LeafSqFree_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:50.340424+00:00
-- url     : https://prove2.me/theorems/04c37613-0204-5605-a1f1-1becd35d5fcc
-- title:
--   Leaf Sq Pf: Leaf Sq Free of
-- statement:
--   The Leaf Sq Pf construction uses the Leaf Sq Free of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L76-L81

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf

theorem LateralTheory.E.LeafSqPf.LeafSqFree_of (hSP : LeafSheafPush) (hFL : LeafFreeLoc) : LeafSqFree := by sorry
