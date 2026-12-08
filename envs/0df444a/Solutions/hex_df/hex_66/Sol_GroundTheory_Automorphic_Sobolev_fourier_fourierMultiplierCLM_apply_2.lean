-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.fourier_fourierMultiplierCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:06.209274+00:00
-- url     : https://prove2.me/submissions/4d7d6fbf-d890-45d5-a3bc-c3e05e52e329

import Mathlib
import Definitions.hex_16.hex_48.Def_GroundTheory_AutomorphicForms_PartialDifferential_Sobolev
import Definitions.hex_b2.hex_52.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevDuality
import Definitions.hex_49.hex_f5.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevMollifier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {m : E → ℂ} {C s t : ℝ}
theorem solution (m : E → ℂ) (u : 𝓢'(E, F)) (φ : 𝓢(E, ℂ)) :
    𝓕 (fourierMultiplierCLM F m u) φ = 𝓕 u (SchwartzMap.smulLeftCLM ℂ m φ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fourierMultiplierCLM; try unfold SchwartzMap.smulLeftCLM; first | rfl | simp_all | ring | omega | grind | aesop)
