-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.mul_phiMatrix_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:25.227138+00:00
-- url     : https://prove2.me/submissions/f0ebfe95-b8f0-42fd-b10b-5828c47e99ef

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_3c.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_apply
import Theorems.hex_ad.hex_04.Thm_GroundTheory_PAdicHodge_PhiModule_repr_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk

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
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[φ] M} {I N : Submodule R M} (hIN : I ≤ N)
    (hI : IsStable Φ I) (hN : IsStable Φ N) (bI : Basis ι R I) (bN : Basis ι R N) :
    (Matrix.of fun k j => bN.repr (Submodule.inclusion hIN (bI j)) k) *
        phiMatrix bI (restrict Φ I hI) =
      phiMatrix bN (restrict Φ N hN) *
        (Matrix.of fun k j => bN.repr (Submodule.inclusion hIN (bI j)) k).map φ := by
  ext k j
  have hlin : ∀ y : I, ∑ m, bN.repr (Submodule.inclusion hIN (bI m)) k * bI.repr y m =
      bN.repr (Submodule.inclusion hIN y) k := by
    intro y
    have := congrArg (fun z => bN.repr (Submodule.inclusion hIN z) k) (bI.sum_repr y)
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have e1 : Submodule.inclusion hIN (restrict Φ I hI (bI j)) =
      restrict Φ N hN (Submodule.inclusion hIN (bI j)) := rfl
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, phiMatrix_apply]
  rw [hlin, e1, repr_phi]
  simp [Matrix.mul_apply, mulVec, dotProduct, phiMatrix_apply]
end GroundTheory.PAdicHodge.PhiModule
