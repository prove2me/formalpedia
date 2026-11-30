-- Prove2me | Theorems.hex_08.hex_ff.Thm_GlobalTheory_LowestTypeDrop_shape_lists
-- name    : GlobalTheory.LowestTypeDrop.shape_lists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:06.008294+00:00
-- url     : https://prove2.me/theorems/08ff0d67-e4ac-57c2-92b6-f2316bf243cc
-- title:
--   Lowest Type Drop: shape lists
-- statement:
--   The Lowest Type Drop construction uses the shape lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L149-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L149-L161

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.shape_lists {p q : ℕ} (S O T U : List ℚ) (c : ℚ) (hp : S.length = p) (hq : O.length = q)
    (hT : T.length = p) (hU : U.length = q)
    (h : shiftNu c (blattner (ofBlocks (p := p) (q := q) S O)) = ofBlocks T U) :
    S.map (fun x => x + rl S O x - c) = T ∧ O.map (fun x => x + rl O S x + c) = U := by sorry
