-- Prove2me | Theorems.hex_44.hex_10.Thm_GlobalTheory_HSShort_bertiniNF_of_bertini
-- name    : GlobalTheory.HSShort.bertiniNF_of_bertini
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:14:29.881306+00:00
-- url     : https://prove2.me/theorems/44104fe8-0228-531a-bdc3-87b6554d2681
-- title:
--   HSShort: bertini NF of bertini
-- statement:
--   The HSShort construction uses the bertini NF of bertini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniNumberFieldOfHilbertSamuel.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BertiniNumberFieldOfHilbertSamuel.lean#L9-L12

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_14.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniSimpleZerosGenericSectionsStatement
import Definitions.hex_09.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniNumberFieldOfHilbertSamuel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort

theorem GlobalTheory.HSShort.bertiniNF_of_bertini (h : Bertini) : BertiniNF := by sorry
