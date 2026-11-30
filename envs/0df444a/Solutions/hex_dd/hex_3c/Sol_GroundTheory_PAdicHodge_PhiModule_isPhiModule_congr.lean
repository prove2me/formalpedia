-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.isPhiModule_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:45.619262+00:00
-- url     : https://prove2.me/submissions/d414232c-9780-4e39-afb0-87d1a33cb7fe

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_25.hex_34.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_map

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
theorem _root_.solution {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] [Module.Free R M]
    [Module.Finite R M] (e : M ≃ₗ[R] M₂) {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}
    (he : ∀ x, e (Φ x) = Φ₂ (e x)) : IsPhiModule Φ ↔ IsPhiModule Φ₂ := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [isPhiModule_iff_isUnit_det b, isPhiModule_iff_isUnit_det (b.map e), phiMatrix_map b e he]
end GroundTheory.PAdicHodge.PhiModule
