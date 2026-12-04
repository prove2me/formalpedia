-- Prove2me | Theorems.hex_2e.hex_44.Thm_GroundTheory_Automorphic_MultiplicityOne_rconv_mul_finOne
-- name    : GroundTheory.Automorphic.MultiplicityOne.rconv_mul_finOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:37.325548+00:00
-- url     : https://prove2.me/theorems/2e44872a-73fd-56ee-a602-a421cd273118
-- title:
--   Multiplicity One: rconv mul fin One
-- statement:
--   The Multiplicity One construction uses the rconv mul fin One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L156-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L156-L163

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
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
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.MultiplicityOne.rconv_mul_finOne {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ}
    {u : AdelicGLn.integralFiniteGL K n} (hf : ∀ x, f (finOne K n u * x) = f x)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (x : normOneGL K n) :
    rconv Γ₁ μ f φ (x * finOne K n u) = rconv Γ₁ μ f φ x := by sorry
