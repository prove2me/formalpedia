-- Prove2me | Theorems.hex_0b.hex_d0.Thm_LateralTheory_E_LeafSqPf_square_of_pushout_and_free_local
-- name    : LateralTheory.E.LeafSqPf.square_of_pushout_and_free_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:50.260355+00:00
-- url     : https://prove2.me/theorems/0bd05d44-360f-5a87-bef2-0989c9774796
-- title:
--   Leaf Sq Pf: square of pushout and free local
-- statement:
--   The Leaf Sq Pf construction uses the square of pushout and free local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean#L83-L83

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

theorem LateralTheory.E.LeafSqPf.square_of_pushout_and_free_local (hSP : LeafSheafPush) (hFL : LeafFreeLoc) : LeafSq := by sorry
