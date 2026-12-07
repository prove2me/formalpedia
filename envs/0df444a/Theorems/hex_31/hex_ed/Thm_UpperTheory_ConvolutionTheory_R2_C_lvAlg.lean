-- Prove2me | Theorems.hex_31.hex_ed.Thm_UpperTheory_ConvolutionTheory_R2_C_lvAlg
-- name    : UpperTheory.ConvolutionTheory.R2.C.lvAlg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:35.725622+00:00
-- url     : https://prove2.me/theorems/31ed458e-ce99-515a-b72a-a9b7b9a831c2
-- title:
--   C: lv Alg
-- statement:
--   The C construction uses the lv Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/TorusEq.lean#L72-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/TorusEq.lean#L72-L93

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_56.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_TorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C

theorem UpperTheory.ConvolutionTheory.R2.C.lvAlg :
    ∀ (F : Type) [Field F] [NumberField F] (H : Subgroup (G1 F)) (R : Subring (A F)) (I : AddSubgroup (A F)), (∀ r ∈ R, ∀ x ∈ I, r * x ∈ I) →
    (∀ b ∈ I, nU b ∈ H ∧ wW F * nU b * (wW F)⁻¹ ∈ H) → ∀ (g : G1 F) (u : (A F)ˣ), g 0 0 ∈ R → g 0 1 ∈ I → g 1 0 ∈ I → (u : A F) ∈ R →
    ((u⁻¹ : (A F)ˣ) : A F) ∈ R → ∀ ε ∈ I, ∀ x ∈ I, ∀ y ∈ I, g 1 1 + g 1 0 * ε = u → ((u⁻¹ : (A F)ˣ) : A F) = 1 + x * y → g ∈ H := by sorry
