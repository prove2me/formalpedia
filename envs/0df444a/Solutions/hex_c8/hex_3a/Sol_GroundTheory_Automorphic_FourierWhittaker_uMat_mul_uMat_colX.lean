-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.uMat_mul_uMat_colX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:12:54.049141+00:00
-- url     : https://prove2.me/submissions/d3fab00d-af58-4887-9734-f673a742d9bf

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Theorems.hex_48.hex_49.Thm_GroundTheory_Automorphic_FourierWhittaker_uN_add
import Theorems.hex_e3.hex_a0.Thm_GroundTheory_Automorphic_FourierWhittaker_uN_mul_uN_colX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {k : ℕ} {Y : Pos n → R} (hY : ∀ p : Pos n, p.1.2.val ≤ k → Y p = 0)
    (x : Fin k → R) : uMat Y * uMat (colX k x) = uMat (Y + colX k x) := by
  rw [uMat, uMat, uMat, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    uN_mul_uN_colX hY, add_zero, uN_add, add_assoc]
end GroundTheory.Automorphic.FourierWhittaker
