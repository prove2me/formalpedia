-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_finOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:32:05.640217+00:00
-- url     : https://prove2.me/submissions/cc396b69-b71c-47e9-a566-6ae3bbf42062

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_8b.hex_b9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_inv_mul_finOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (g : normOneGL K n → ℂ) (u : AdelicGLn.integralFiniteGL K n)
    (hg : ∀ x, g (finOne K n u * x) = g x) (x : normOneGL K n) :
    archConvFun ν β g (finOne K n u * x) = archConvFun ν β g x := by
  unfold archConvFun
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  change (β A : ℂ) * g ((archProj K n A)⁻¹ * (finOne K n u * x)) =
    (β A : ℂ) * g ((archProj K n A)⁻¹ * x)
  rw [← mul_assoc, archProj_inv_mul_finOne, mul_assoc, hg]
end GroundTheory.Automorphic.CuspidalSpectrum
