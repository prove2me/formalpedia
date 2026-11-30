-- Prove2me | Theorems.hex_43.hex_41.Thm_GlobalTheory_Core_Rk_two_eDiag_lt
-- name    : GlobalTheory.Core.Rk.two_eDiag_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:48.377156+00:00
-- url     : https://prove2.me/theorems/43411f43-0922-55e1-8360-e61594d66edc
-- title:
--   Rk: two e Diag lt
-- statement:
--   The Rk construction uses the two e Diag lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L39-L57

import Mathlib
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk

theorem GlobalTheory.Core.Rk.two_eDiag_lt : ∀ (D : D7) (u : D.what₂.Word) (L C : ℝ), 5 ≤ C * mfL D L → 4 * D.R.f + 1 ≤ (D.mem u).A.T → 2 * eDiag D L C < 1 - (D.R.f : ℝ) / (((D.mem u).A.T : ℝ) - 1) := by sorry
