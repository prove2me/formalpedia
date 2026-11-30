-- Prove2me | Theorems.hex_2c.hex_61.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafFreePb
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafFreePb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:48.155945+00:00
-- url     : https://prove2.me/theorems/2c615456-bfba-548d-937a-0ab408b4dc32
-- title:
--   Exc Sp: leaf Free Pb
-- statement:
--   The Exc Sp construction uses the leaf Free Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/IsPullbackOfApp.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/IsPullbackOfApp.lean#L71-L79

import Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
import Definitions.hex_df.hex_7c.Def_Development_EtaleCohomology_CohomologicalPurity_IsPullbackOfApp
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

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafFreePb : LeafFreePb := by sorry
