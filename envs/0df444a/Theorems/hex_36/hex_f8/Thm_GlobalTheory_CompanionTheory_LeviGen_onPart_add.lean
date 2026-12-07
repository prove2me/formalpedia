-- Prove2me | Theorems.hex_36.hex_f8.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_add
-- name    : GlobalTheory.CompanionTheory.LeviGen.onPart_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:46.592215+00:00
-- url     : https://prove2.me/theorems/36f8c595-5a96-50de-a3a2-afa7667a9216
-- title:
--   Levi Gen: on Part add
-- statement:
--   The Levi Gen construction uses the on Part add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L141-L146

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n : ℕ} {J : Matrix (Fin n) (Fin n) A}
variable {Q Q' G H : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.CompanionTheory.LeviGen.onPart_add (h0 : Q * Q' = 0) (hc : G * Q' = Q' * G) :
    onPart Q G * onPart Q' G = onPart (Q + Q') G := by sorry
