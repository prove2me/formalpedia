-- Prove2me | Theorems.hex_04.hex_bf.Thm_GlobalTheory_JointHarm_Sep_mixed
-- name    : GlobalTheory.JointHarm.Sep.mixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:00.156629+00:00
-- url     : https://prove2.me/theorems/04bfd413-23a1-5693-9a38-4faea387b61e
-- title:
--   Sep: mixed
-- statement:
--   The Sep construction uses the mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L93-L102

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {k l n : ℕ}

theorem GlobalTheory.JointHarm.Sep.mixed {z : Fin k × Fin n → σ} {y : Fin l × Fin n → σ} {A B : Fin n → ℕ}
    {P : MvPolynomial σ ℂ} (h : Sep z y A B P) (hAB : ∀ t, A t = 0 ∨ B t = 0) :
    P ∈ harmSub z y ∧ (∀ i j, i < j → mixedOp ℂ z y i j P = 0) ∧
      ∀ t, mixedOp ℂ z y t t P = ((A t : ℂ) - B t) • P := by sorry
