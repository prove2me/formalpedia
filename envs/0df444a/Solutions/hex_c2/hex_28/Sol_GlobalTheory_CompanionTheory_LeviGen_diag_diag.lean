-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.diag_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:31.429959+00:00
-- url     : https://prove2.me/submissions/03ab95b0-f27d-4619-9b32-3fdcef173c4e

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
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution (d e : Fin r → A) {m : Type} (M : Matrix (Fin r) m A) :
    diagonal d * (diagonal e * M) = diagonal (d * e) * M := by
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]; rfl
end GlobalTheory.CompanionTheory.LeviGen
