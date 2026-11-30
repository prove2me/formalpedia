-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.IsEquivariant.quotKerEquivRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:44.226026+00:00
-- url     : https://prove2.me/submissions/a3e3f581-c2f0-481c-9081-9ad87db70866

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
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
variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
variable {f : M →ₗ[R] M₂} {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}
namespace GroundTheory.PAdicHodge.PhiModule
namespace IsEquivariant
theorem _root_.solution (hf : IsEquivariant f Φ Φ₂) (x : M ⧸ LinearMap.ker f) :
    f.quotKerEquivRange (quot Φ _ hf.isStable_ker x) =
      restrict Φ₂ _ hf.isStable_range (f.quotKerEquivRange x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply Subtype.ext
  simp [quot_mk, LinearMap.quotKerEquivRange_apply_mk, hf x]
end IsEquivariant
end GroundTheory.PAdicHodge.PhiModule
