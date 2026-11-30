-- Prove2me | Theorems.hex_43.hex_ed.Thm_GlobalTheory_DefPt_Model_nonempty_tIdx
-- name    : GlobalTheory.DefPt.Model.nonempty_tIdx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:26.357286+00:00
-- url     : https://prove2.me/theorems/43ed51ac-4895-5b67-a28c-2a2582fa8b0e
-- title:
--   Model: nonempty t Idx
-- statement:
--   The Model construction uses the nonempty t Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L139-L140

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}

theorem GlobalTheory.DefPt.Model.nonempty_tIdx (la : ∀ t, Fin (N t) → ℕ) (h : ∀ t, Antitone (la t)) : Nonempty (TIdx la) := by sorry
