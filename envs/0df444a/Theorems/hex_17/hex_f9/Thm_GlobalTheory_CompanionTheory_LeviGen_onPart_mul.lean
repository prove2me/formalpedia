-- Prove2me | Theorems.hex_17.hex_f9.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_mul
-- name    : GlobalTheory.CompanionTheory.LeviGen.onPart_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:12.657543+00:00
-- url     : https://prove2.me/theorems/17f94ea3-744b-55a5-8833-a7b6aa46fda0
-- title:
--   Levi Gen: on Part mul
-- statement:
--   The Levi Gen construction uses the on Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L148-L152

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

theorem GlobalTheory.CompanionTheory.LeviGen.onPart_mul (hQ : Q * Q = Q) (hc : H * Q = Q * H) : onPart Q G * onPart Q H = onPart Q (G * H) := by sorry
