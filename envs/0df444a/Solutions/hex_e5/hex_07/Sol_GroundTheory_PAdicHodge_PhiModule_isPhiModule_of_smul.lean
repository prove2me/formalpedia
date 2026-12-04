-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isPhiModule_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:25.794677+00:00
-- url     : https://prove2.me/submissions/6191584b-8ec1-4453-9084-5aa96a8d8d2b

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_0d.hex_3c.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_smul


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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {Ψ : M →ₛₗ[φ] M} {c : R} (h : IsPhiModule (c • Ψ)) : IsPhiModule Ψ := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [isPhiModule_iff_isUnit_det b, phiMatrix_smul, det_smul] at h
  rw [isPhiModule_iff_isUnit_det b]
  exact isUnit_of_mul_isUnit_right h
end GroundTheory.PAdicHodge.PhiModule
