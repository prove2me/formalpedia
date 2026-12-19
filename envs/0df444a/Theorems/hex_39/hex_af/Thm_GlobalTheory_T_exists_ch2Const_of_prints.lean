-- Prove2me | Theorems.hex_39.hex_af.Thm_GlobalTheory_T_exists_ch2Const_of_prints
-- name    : GlobalTheory.T.exists_ch2Const_of_prints
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:09:39.900093+00:00
-- url     : https://prove2.me/theorems/39af92fb-a30a-5617-9c17-090566130b2b
-- title:
--   T: exists ch2 Const of prints
-- statement:
--   The T construction uses the exists ch2 Const of prints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Ch2ConstantExistsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Ch2ConstantExistsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_67.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2ConstantExists
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2ConstantExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ch2Const_of_prints : Hypotheses2 → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ArithRiemannRoch → ∃ r, GlobalTheory.CovTest.Ch2Const r := by sorry
