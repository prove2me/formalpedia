-- Prove2me | Theorems.hex_19.hex_ff.Thm_GroundTheory_Automorphic_CuspidalProjection_isTraceClass_cuspRep_conv
-- name    : GroundTheory.Automorphic.CuspidalProjection.isTraceClass_cuspRep_conv
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:36.556406+00:00
-- url     : https://prove2.me/theorems/19ff4387-cfbc-522e-b3aa-94c357c70781
-- title:
--   Cuspidal Projection: is Trace Class cusp Rep conv
-- statement:
--   The Cuspidal Projection construction uses the is Trace Class cusp Rep conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L170-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L170-L185

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous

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
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalProjection.isTraceClass_cuspRep_conv (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
    {β₁ β₂ : ArchMatrix K n → ℝ} (hβ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β₁)
    (hβ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β₂) (hβc₁ : HasCompactSupport β₁)
    (hβc₂ : HasCompactSupport β₂)
    (hβu₁ : tsupport β₁ ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (hβu₂ : tsupport β₂ ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U₁ U₂ : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU₁ : IsOpen (U₁ : Set (AdelicGLn.integralFiniteGL K n)))
    (hU₂ : IsOpen (U₂ : Set (AdelicGLn.integralFiniteGL K n)))
    (g₁ g₂ : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    IsTraceClass ((cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ
      (conv μ (archConv ν hβ₁.continuous hβc₁ hβu₁ (finAvg U₁ hU₁ g₁))
        (archConv ν hβ₂.continuous hβc₂ hβu₂ (finAvg U₂ hU₂ g₂))))) := by sorry
