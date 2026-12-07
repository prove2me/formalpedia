-- Prove2me | Theorems.hex_1a.hex_22.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_unitary
-- name    : GlobalTheory.CompanionTheory.LeviGen.onPart_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:22.677674+00:00
-- url     : https://prove2.me/theorems/1a224088-6162-58ad-8164-801d491c1fe7
-- title:
--   Levi Gen: on Part unitary
-- statement:
--   The Levi Gen construction uses the on Part unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L168-L179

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

theorem GlobalTheory.CompanionTheory.LeviGen.onPart_unitary (hQ : Q * Q = Q) (hQJ : cT s Q * J = J * Q) (hc : G * Q = Q * G)
    (hu : cT s G * J * G = J) (hGH : G * H = 1) (hHG : H * G = 1) :
    cT s (onPart Q G) * J * onPart Q G = J := by sorry
