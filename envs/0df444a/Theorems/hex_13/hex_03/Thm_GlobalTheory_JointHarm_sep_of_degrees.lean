-- Prove2me | Theorems.hex_13.hex_03.Thm_GlobalTheory_JointHarm_sep_of_degrees
-- name    : GlobalTheory.JointHarm.sep_of_degrees
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:47.78008+00:00
-- url     : https://prove2.me/theorems/1303e135-a883-54da-b6c7-2941ca962606
-- title:
--   Joint Harm: sep of degrees
-- statement:
--   The Joint Harm construction uses the sep of degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L63-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L63-L81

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

theorem GlobalTheory.JointHarm.sep_of_degrees {z : Fin k × Fin n → σ} {y : Fin l × Fin n → σ}
    (hz : Function.Injective z) (hzy : ∀ u w, z u ≠ y w) {A B : Fin n → ℕ} {P : MvPolynomial σ ℂ}
    (hA : ∀ m ∈ P.support, ∀ t, ∑ i, m (z (i, t)) = A t)
    (hB : ∀ m ∈ P.support, ∀ t, ∑ i, m (y (i, t)) = B t)
    (hup : ∀ i j, i < j → mixedOp ℂ z y i j P = 0) : Sep z y A B P := by sorry
