-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.wProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:44:00.258837+00:00
-- url     : https://prove2.me/submissions/51cabf90-92e8-4a75-a2cd-55d2b60c7a6c

import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution {j : ℤ} {x : H} (hx : x ∈ weightSpace σ j) : wProj σ j x = x  := by
  unfold wProj
  have key : ∀ θ : ℝ, chi j (-θ) • σ (kMat θ) x = x := fun θ => by
    rw [hx θ, smul_smul]
    have : chi j (-θ) * chi j θ = 1 := by
      simp only [chi, ← Complex.exp_add]
      push_cast
      ring_nf
      simp
    rw [this, one_smul]
  simp_rw [key]
  rw [intervalIntegral.integral_const]
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  rw [sub_zero, ← Complex.coe_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]

