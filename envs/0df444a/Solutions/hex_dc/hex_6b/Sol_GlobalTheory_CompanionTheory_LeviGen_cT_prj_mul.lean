-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.cT_prj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:41.227783+00:00
-- url     : https://prove2.me/submissions/1f263a04-2b2f-41a6-a7f6-6527440fe71b

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_83.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_LeviGen_cT_add__ead23c5e0e66
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_prX_mul
import Theorems.hex_42.hex_69.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_prY_mul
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
theorem _root_.solution (hs : ∀ a, s (s a) = a) (hJ : cT s J = J) {d : Fin r → A} (hd : ∀ i, s (d i) = d i) :
    cT s (prj s J X Y d) * J = J * prj s J X Y d := by
  have e : (fun i => s (d i)) = d := funext hd
  rw [prj, cT_add', Matrix.add_mul, cT_prX_mul hs hJ, cT_prY_mul hs hJ, e, Matrix.mul_add, add_comm]
end GlobalTheory.CompanionTheory.LeviGen
