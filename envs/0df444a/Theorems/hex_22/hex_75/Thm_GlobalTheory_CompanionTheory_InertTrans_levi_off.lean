-- Prove2me | Theorems.hex_22.hex_75.Thm_GlobalTheory_CompanionTheory_InertTrans_levi_off
-- name    : GlobalTheory.CompanionTheory.InertTrans.levi_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T16:49:50.104981+00:00
-- url     : https://prove2.me/theorems/2275cddc-73e4-4895-b288-b23bf383054e
-- title:
--   Inert Trans: levi off
-- statement:
--   The Inert Trans construction uses the levi off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SphericalTransitiveOfLevi.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SphericalTransitiveOfLevi.lean#L51-L57

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fe.hex_49.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalTransitiveOfLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertTrans
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertTrans.levi_off {ϖ : L} {a : ℤ} {g : GU σ N} {m : GU σ (N + 2)} (h : IsLeviElt ϖ a g m) :
    (∀ l, mat m 0 (mid l) = 0) ∧ (∀ l, mat m (mid l) 0 = 0) ∧ mat m 0 (Fin.last (N + 1)) = 0 ∧
      mat m (Fin.last (N + 1)) 0 = 0 ∧ (∀ l, mat m (mid l) (Fin.last (N + 1)) = 0) ∧
      ∀ l, mat m (Fin.last (N + 1)) (mid l) = 0 := by sorry
