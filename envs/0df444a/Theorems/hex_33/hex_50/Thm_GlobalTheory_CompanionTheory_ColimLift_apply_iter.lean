-- Prove2me | Theorems.hex_33.hex_50.Thm_GlobalTheory_CompanionTheory_ColimLift_apply_iter
-- name    : GlobalTheory.CompanionTheory.ColimLift.apply_iter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:03.098519+00:00
-- url     : https://prove2.me/theorems/335064d2-3303-5054-b20f-3f0e256bc451
-- title:
--   Colim Lift: apply iter
-- statement:
--   The Colim Lift construction uses the apply iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftOfSurjKer.lean#L9-L18

import Mathlib
import Definitions.hex_b2.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftOfSurjKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimLift
variable {G : ℕ → Type} [∀ n, CommRing (G n)] (f : ∀ n, G n →+* G (n + 1))
  {L : Type} [CommRing L] (ι : ∀ n, G n →+* L)
  (t : ∀ n k, G n → G (n + k))

theorem GlobalTheory.CompanionTheory.ColimLift.apply_iter {T : Type} (y : ∀ n, G n → T)
    (t0 : ∀ n x, t n 0 x = x) (tS : ∀ n k x, t n (k + 1) x = f (n + k) (t n k x))
    (hy : ∀ n x, y (n + 1) (f n x) = y n x) (n k : ℕ) (x : G n) :
    y (n + k) (t n k x) = y n x := by sorry
