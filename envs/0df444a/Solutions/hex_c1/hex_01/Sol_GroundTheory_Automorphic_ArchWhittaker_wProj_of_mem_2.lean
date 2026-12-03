-- Prove2me | solution 2 for GroundTheory.Automorphic.ArchWhittaker.wProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:13.195059+00:00
-- url     : https://prove2.me/submissions/e2dace5f-3bb9-4f2b-a9a2-cc0e6e635a9e

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Theorems.hex_bf.hex_fb.Thm_GroundTheory_Automorphic_ArchWhittaker_chi_mul_chi_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {j : ℤ} {x : H} (hx : x ∈ weightSpace σ j) : wProj σ j x = x := by
  have : (fun θ : ℝ => chi j (-θ) • σ (kMat θ) x) = fun _ => x := by
    funext θ
    rw [hx θ, smul_smul, mul_comm, chi_mul_chi_neg, one_smul]
  rw [wProj, this, intervalIntegral.integral_const, sub_zero]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  rw [← Complex.coe_smul, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hπ), one_smul]
end GroundTheory.Automorphic.ArchWhittaker
