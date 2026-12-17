-- Prove2me | Theorems.hex_03.hex_db.Thm_GlobalTheory_NormBigProof_squareBottomHalfRankSum_le_halfRank
-- name    : GlobalTheory.NormBigProof.squareBottomHalfRankSum_le_halfRank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:51:24.788797+00:00
-- url     : https://prove2.me/theorems/03db515a-6f93-53ec-9616-c41923737548
-- title:
--   Norm Big Proof: square Bottom Half Rank Sum le half Rank
-- statement:
--   The Norm Big Proof construction uses the square Bottom Half Rank Sum le half Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormBigOfNonvanishing.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormBigOfNonvanishing.lean#L14-L16

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLFunctionBottomPairStatement
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairNormNeZeroStatement
import Definitions.hex_74.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormBigOfNonvanishing
import Theorems.hex_61.hex_a8.Thm_GlobalTheory_SqTop_squareBottomHalfRankSum_le_halfRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory.SqTop GlobalTheory.FunObj.SqNum
open GlobalTheory.NormSum (Pair)
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory GlobalTheory.NormBigProof

theorem GlobalTheory.NormBigProof.squareBottomHalfRankSum_le_halfRank (D : Formalism.BasicNotions.D7) (i j : ℕ) : h0 D i j ≤ halfRank D i j := by sorry
