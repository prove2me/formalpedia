-- Prove2me | Theorems.hex_0b.hex_2e.Thm_UpperTheory_ConvolutionTheory_K_traceKer
-- name    : UpperTheory.ConvolutionTheory.K.traceKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:53.979723+00:00
-- url     : https://prove2.me/theorems/0b2e5208-3ef9-4a52-9252-80dd35e020dc
-- title:
--   K: trace Ker
-- statement:
--   The K construction uses the trace Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TraceKer.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TraceKer.lean#L29-L49

import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_5c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TraceKer
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.traceKer :
    ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
      (A M B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (k₁ k₂ : X → Lp ℂ 2 ν), MemLp k₁ 2 ν → MemLp k₂ 2 ν →
      IsHilbertSchmidt A → IsHilbertSchmidt B →
      (∀ φ, (A φ : X → ℂ) =ᵐ[ν] fun x => ⟪k₁ x, φ⟫_ℂ) →
      (∀ φ, (ContinuousLinearMap.adjoint B φ : X → ℂ) =ᵐ[ν] fun x => ⟪k₂ x, φ⟫_ℂ) →
      trace (A ∘L M ∘L B) = ∫ x, ⟪k₁ x, M (k₂ x)⟫_ℂ ∂ν := by sorry
