-- Prove2me | solution 1 for GlobalTheory.Sieg.ThInv.th_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:18.937975+00:00
-- url     : https://prove2.me/submissions/38cce8ab-d39b-4d4f-b314-ce9517c1b3d4

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JacobiTripleProductTwoVariableTheta
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasDerivAtOddJacobiThetaZeroEtaCube
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelModularSTransform
import Theorems.hex_10.hex_f2.Thm_GlobalTheory_Sieg_ThInv_oddTheta_eq
import Theorems.hex_22.hex_dd.Thm_GlobalTheory_Sieg_ThInv_eta_S
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_Sieg_ThInv_coe_S_smul
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_Sieg_ThInv_oddTheta_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperHalfPlane hiding I
open scoped Real MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.ThInv
open GlobalTheory.ThetaWeberRoad GlobalTheory.ThetaWeberRoad.OddDeriv
namespace GlobalTheory.Sieg.ThInv
theorem _root_.solution : ∀ (τ : ℍ) (z : ℂ), th (z / (τ : ℂ)) (ModularGroup.S • τ) =
    -Complex.I * ee (z ^ 2 / (2 * (τ : ℂ))) * th z τ := by
  intro τ z
  have h := oddTheta_S τ z
  rw [oddTheta_eq, oddTheta_eq] at h
  have hne : I * ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ModularForm.eta_ne_zero (ModularGroup.S • τ).2)
  refine mul_left_cancel₀ hne ?_
  rw [h, coe_S_smul, eta_S]
  ring
end GlobalTheory.Sieg.ThInv
