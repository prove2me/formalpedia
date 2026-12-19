-- Prove2me | Theorems.hex_42.hex_e8.Thm_UpperTheory_ConvolutionTheory_C_Sf_fixU_locU
-- name    : UpperTheory.ConvolutionTheory.C.Sf.fixU_locU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:00:42.59975+00:00
-- url     : https://prove2.me/theorems/42e8fedd-72c2-510d-907c-b742049a967f
-- title:
--   Sf: fix U loc U
-- statement:
--   The Sf construction uses the fix U loc U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/LocUApply.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/LocUApply.lean#L21-L29

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_5b.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SfDefs
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.C.Sf.fixU_locU (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) (J : Subgroup (Gw n w)) :
    fixU (locU μ w) J = fixL μ w J := by sorry
