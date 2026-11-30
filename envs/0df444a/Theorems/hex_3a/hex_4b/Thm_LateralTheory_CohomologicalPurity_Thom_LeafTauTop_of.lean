-- Prove2me | Theorems.hex_3a.hex_4b.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTauTop_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTauTop_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:24.658542+00:00
-- url     : https://prove2.me/theorems/3a4bd857-e419-55d1-8a76-75d1c9204884
-- title:
--   Thom: Leaf Tau Top of
-- statement:
--   The Thom construction uses the Leaf Tau Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L49-L49

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_eb.hex_74.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauTopPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafTauTop_of : LeafTauTop := by sorry
