-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.phiMatrix_iterate_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:10:54.946647+00:00
-- url     : https://prove2.me/submissions/7d06bea3-4de4-4b7e-998b-b1dd270fe12d

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply
import Theorems.hex_ad.hex_04.Thm_GroundTheory_PAdicHodge_PhiModule_repr_phi
import Theorems.hex_eb.hex_3e.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_succ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (v : UnitOrd R φ) [Nontrivial R]
variable [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) (d : ℕ) :
    phiMatrix b (iterate Φ (d + 1)) = phiMatrix b Φ * (phiMatrix b (iterate Φ d)).map φ := by
  ext i j
  rw [phiMatrix_apply, iterate_succ_apply, repr_phi]
  simp [Matrix.mul_apply, mulVec, dotProduct, phiMatrix_apply]
end GroundTheory.PAdicHodge.PhiModule
