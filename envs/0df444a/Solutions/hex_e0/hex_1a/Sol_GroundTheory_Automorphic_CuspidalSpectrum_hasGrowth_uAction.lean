-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.hasGrowth_uAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:51:02.178217+00:00
-- url     : https://prove2.me/submissions/942a5348-8e5d-4c0e-9304-2c36178e4cec

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_bc.hex_3b.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_of_eq_integral
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {N : ℕ} (u : UEnv K n) :
    ∀ {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ), HasGrowth φ N →
      HasGrowth (uAction u ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) N := by
  induction u using UEnv.induction with
  | halg r =>
    intro φ hφ hN
    rw [coe_uAction_algebraMap]
    obtain ⟨C, hC⟩ := hN
    refine ⟨|r| * C, fun g => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (abs_nonneg r)
  | hι X =>
    intro φ hφ hN
    let _ : MeasurableSpace (archGroup K n) := borel _
    have _ : BorelSpace (archGroup K n) := ⟨rfl⟩
    obtain ⟨D, hD, hDc, hrep⟩ := exists_integral_uAction_ι hφ Measure.haar X
    exact hN.of_eq_integral Measure.haar hD hDc hrep
  | hmul a b ha hb =>
    intro φ hφ hN
    rw [coe_uAction_mul]
    exact ha (hφ.uAction b) (hb hφ hN)
  | hadd a b ha hb =>
    intro φ hφ hN
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact (ha hφ hN).add (hb hφ hN)
end GroundTheory.Automorphic.CuspidalSpectrum
