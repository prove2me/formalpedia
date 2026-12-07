-- Prove2me | Theorems.hex_42.hex_69.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_prY_mul
-- name    : GlobalTheory.CompanionTheory.LeviGen.cT_prY_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:39.253555+00:00
-- url     : https://prove2.me/theorems/426934bb-85da-589a-9a20-db222cda1731
-- title:
--   Levi Gen: c T pr Y mul
-- statement:
--   The Levi Gen construction uses the c T pr Y mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L122-L124

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}

theorem GlobalTheory.CompanionTheory.LeviGen.cT_prY_mul (hs : ∀ a, s (s a) = a) (hJ : cT s J = J) (d : Fin r → A) :
    cT s (prY s J X Y d) * J = J * prX s J X Y (fun i => s (d i)) := by sorry
