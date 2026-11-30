-- Prove2me | Theorems.hex_45.hex_be.Thm_LateralTheory_E_LeafPairExtPf_LeafPairExt_of
-- name    : LateralTheory.E.LeafPairExtPf.LeafPairExt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:01.524719+00:00
-- url     : https://prove2.me/theorems/45be257a-045c-558d-b252-e0bcaed0835d
-- title:
--   Leaf Pair Ext Pf: Leaf Pair Ext of
-- statement:
--   The Leaf Pair Ext Pf construction uses the Leaf Pair Ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairExtPf.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairExtPf.lean#L47-L53

import Definitions.hex_30.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairGPf
import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_ec.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairExtPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitPairGPf

theorem LateralTheory.E.LeafPairExtPf.LeafPairExt_of (h1 : LeafActSgl) (h2 : LeafExtAlongAug) : LeafPairExt := by sorry
