-- Prove2me | Theorems.hex_3a.hex_32.Thm_Formalism_MainNotions_EmbeddingTypes_sum_lenW_le
-- name    : Formalism.MainNotions.EmbeddingTypes.sum_lenW_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:06:52.398846+00:00
-- url     : https://prove2.me/theorems/3a325e00-d8f6-5369-bd3e-2d572e042a99
-- title:
--   Embedding Types: sum len W le
-- statement:
--   The Embedding Types construction uses the sum len W le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L493-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L493-L512

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes

theorem Formalism.MainNotions.EmbeddingTypes.sum_lenW_le {P : Type} [DecidableEq P] (row col : Finset P) (hd : Disjoint row col)
    (lenW colB rowB : P → ℚ) (back : P → P) (hback : ∀ v ∈ row, back v ∈ col)
    (hinj : Set.InjOn back row) (hcol : ∀ u ∈ col, lenW u ≤ colB u)
    (hrow : ∀ v ∈ row, lenW v ≤ rowB (back v)) (hnn : ∀ u ∈ col, 0 ≤ rowB u) :
    ∑ w ∈ row ∪ col, lenW w ≤ ∑ u ∈ col, (colB u + rowB u) := by sorry
