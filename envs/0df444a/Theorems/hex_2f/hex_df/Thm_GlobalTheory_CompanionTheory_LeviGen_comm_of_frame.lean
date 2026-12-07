-- Prove2me | Theorems.hex_2f.hex_df.Thm_GlobalTheory_CompanionTheory_LeviGen_comm_of_frame
-- name    : GlobalTheory.CompanionTheory.LeviGen.comm_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:18.978711+00:00
-- url     : https://prove2.me/theorems/2fdfab00-2326-579e-bc1f-54a9ad670dcf
-- title:
--   Levi Gen: comm of frame
-- statement:
--   The Levi Gen construction uses the comm of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L185-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L185-L208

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

theorem GlobalTheory.CompanionTheory.LeviGen.comm_of_frame {m : ℕ} {Z W : Matrix (Fin n) (Fin m) A} (hWZ : cT s W * J * Z = 1) {G H : Matrix (Fin n) (Fin n) A}
    (hu : cT s G * J * G = J) (hGH : G * H = 1) (hHG : H * G = 1) {B C : Matrix (Fin m) (Fin m) A}
    (hZ : G * Z = Z * B) (hW : G * W = W * C) : G * (Z * cT s W * J) = Z * cT s W * J * G := by sorry
