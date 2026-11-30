-- Prove2me | Theorems.hex_1c.hex_fc.Thm_Formalism_MainNotions_UnusedSlot80_BCW_col_arith
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.col_arith
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:50:35.398546+00:00
-- url     : https://prove2.me/theorems/1cfccb54-5293-5b91-9c8a-6114b8bfdd1e
-- title:
--   BCW: col arith
-- statement:
--   The BCW construction uses the col arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L95-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L95-L132

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions

theorem Formalism.MainNotions.UnusedSlot80.BCW.col_arith (n mm' k' : ℕ) (f Lq K : ℕ∞) (x : ℝ) (hn : 0 < n) (hK : K ≠ ⊤)
    (A : (n : ℕ∞) * Lq ≤ f * mm') (B : f * k' = n * K) (hx : (mm' : ℝ) ≤ x * k') :
    ∃ mm k : ℕ, Lq = mm ∧ K = k ∧ (mm : ℝ) ≤ x * k := by sorry
