-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.exists_det_mul_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:51.099876+00:00
-- url     : https://prove2.me/submissions/56bd0988-2b50-406c-9059-23702e962f73

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_d4.hex_6d.Thm_GroundTheory_PAdicHodge_PhiModule_mul_phiMatrix_eq_of_le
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
theorem _root_.solution [IsDomain R] {Φ : M →ₛₗ[φ] M} {I N : Submodule R M}
    (hIN : I ≤ N) (hI : IsStable Φ I) (hN : IsStable Φ N) (bI : Basis ι R I) (bN : Basis ι R N) :
    ∃ f : R, f ≠ 0 ∧ f * (phiMatrix bI (restrict Φ I hI)).det =
      (phiMatrix bN (restrict Φ N hN)).det * φ f := by
  set X : Matrix ι ι R := Matrix.of fun k j => bN.repr (Submodule.inclusion hIN (bI j)) k
  refine ⟨X.det, ?_, ?_⟩
  · intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc0
    have key : Submodule.inclusion hIN (∑ j, c j • bI j) = 0 := by
      apply bN.repr.injective
      ext k
      have := congrFun hc k
      simp only [mulVec, dotProduct, X, Matrix.of_apply, Pi.zero_apply] at this
      simp [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ← this, mul_comm]
    have h2 : ∑ j, c j • bI j = 0 := Submodule.inclusion_injective hIN (by rw [key, map_zero])
    have := bI.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    funext j
    exact this c h2 j
  · rw [← det_mul, mul_phiMatrix_eq_of_le hIN hI hN bI bN, det_mul, RingHom.map_det]
    rfl
end GroundTheory.PAdicHodge.PhiModule
