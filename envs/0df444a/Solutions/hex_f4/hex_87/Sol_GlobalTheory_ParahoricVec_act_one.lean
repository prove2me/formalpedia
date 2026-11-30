-- Prove2me | solution 1 for GlobalTheory.ParahoricVec.act_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:15:52.190888+00:00
-- url     : https://prove2.me/submissions/c0f8d80d-60ea-48f3-a195-2138f17e0771

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))
namespace GlobalTheory.ParahoricVec
theorem _root_.solution (χ : kˣ →* ℂˣ) (p : parab k (two (stdSum (rfl : r + t = r + t)))) :
    ((twist ((extTensor (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)).comp
        (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom) (deltaHalf k (Two (Fin r) (Fin t)))).comp
      (leviProj k (two (stdSum (rfl : r + t = r + t))))) p ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    (leftChar r t χ p : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  show (deltaHalf k (Two (Fin r) (Fin t)) (leviProj k _ p) : ℂ) •
    extTensor (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)
      ((leviTwo k (Fin r) (Fin t)).symm (leviProj k _ p)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
  rw [extTensor_tmul]
  simp only [detRep, ofChar_apply, detChar_apply, MonoidHom.one_apply, Units.val_one, mul_one]
  rw [show ∀ c : ℂ, (1 : ℂ) ⊗ₜ[ℂ] c = c • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) from fun c => by
    rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one], smul_smul]
  rfl
end GlobalTheory.ParahoricVec
