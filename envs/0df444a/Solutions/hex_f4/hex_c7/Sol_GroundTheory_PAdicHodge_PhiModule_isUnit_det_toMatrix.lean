-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isUnit_det_toMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:51.134466+00:00
-- url     : https://prove2.me/submissions/22a43cd6-a873-4817-8974-e3c30e2e8355

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule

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
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b b' : Basis ι R M) : IsUnit (b.toMatrix b').det := by
  refine isUnit_iff_exists_inv.2 ⟨(b'.toMatrix b).det, ?_⟩
  rw [← det_mul, Basis.toMatrix_mul_toMatrix_flip, det_one]
end GroundTheory.PAdicHodge.PhiModule
