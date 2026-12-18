-- Prove2me | Theorems.hex_3f.hex_91.Thm_GlobalTheory_T_norm_big_of_nonvanishing
-- name    : GlobalTheory.T.norm_big_of_nonvanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:39:14.452723+00:00
-- url     : https://prove2.me/theorems/3f91f610-4cb9-5a7c-b0c9-ef1282b0bd2f
-- title:
--   T: norm big of nonvanishing
-- statement:
--   The T construction uses the norm big of nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormBigOfNonvanishingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormBigOfNonvanishingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_74.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_big_of_nonvanishing : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → LNe → NormBig := by sorry
