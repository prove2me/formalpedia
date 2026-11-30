-- Prove2me | Theorems.hex_3a.hex_d6.Thm_LateralTheory_Fin_SFewOf_few_of_statement_holds
-- name    : LateralTheory.Fin.SFewOf.few_of_statement_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:51:09.26587+00:00
-- url     : https://prove2.me/theorems/3ad653f9-8eaa-532a-9354-c358f4a50a7d
-- title:
--   SFew Of: few of statement holds
-- statement:
--   The SFew Of construction uses the few of statement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSFewOf.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/FinSFewOf.lean#L4-L5

import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Definitions.hex_7e.hex_ac.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSFewOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SFewOf

theorem LateralTheory.Fin.SFewOf.few_of_statement_holds : UpperTheory.V.ZK.SFewOf := by sorry
