-- Prove2me | Theorems.hex_3e.hex_fe.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTauU_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafTauU_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:24.720975+00:00
-- url     : https://prove2.me/theorems/3efe4e05-1060-5fca-92ad-251aaec8636a
-- title:
--   Thom: Leaf Tau U of
-- statement:
--   The Thom construction uses the Leaf Tau U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L38-L44

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_56.hex_68.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauUPf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafTauU_of (hG : LeafGeo) : LeafTauU := by sorry
