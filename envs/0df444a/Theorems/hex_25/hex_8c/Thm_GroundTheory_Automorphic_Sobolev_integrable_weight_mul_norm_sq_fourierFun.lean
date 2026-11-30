-- Prove2me | Theorems.hex_25.hex_8c.Thm_GroundTheory_Automorphic_Sobolev_integrable_weight_mul_norm_sq_fourierFun
-- name    : GroundTheory.Automorphic.Sobolev.integrable_weight_mul_norm_sq_fourierFun
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:58:49.812602+00:00
-- url     : https://prove2.me/theorems/258cfef6-7b0d-497c-a3d4-b7906cb9bc99
-- title:
--   Sobolev: integrable weight mul norm sq fourier Fun
-- statement:
--   The Sobolev construction uses the integrable weight mul norm sq fourier Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMollifier.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevMollifier.lean#L52-L60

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

theorem GroundTheory.Automorphic.Sobolev.integrable_weight_mul_norm_sq_fourierFun (u : SobolevSpace E F s) :
    Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖fourierFun u ξ‖ ^ 2) (volume : Measure E) := by sorry
