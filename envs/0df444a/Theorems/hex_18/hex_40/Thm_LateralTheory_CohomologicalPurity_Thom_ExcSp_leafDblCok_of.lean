-- Prove2me | Theorems.hex_18.hex_40.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafDblCok_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafDblCok_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:00.101582+00:00
-- url     : https://prove2.me/theorems/1840632d-f9c5-5f2d-915a-4adadcac2fa3
-- title:
--   Exc Sp: leaf Dbl Cok of
-- statement:
--   The Exc Sp construction uses the leaf Dbl Cok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDblCokPf.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDblCokPf.lean#L41-L52

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_16.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafDblCok_of : LeafDblCok := by sorry
