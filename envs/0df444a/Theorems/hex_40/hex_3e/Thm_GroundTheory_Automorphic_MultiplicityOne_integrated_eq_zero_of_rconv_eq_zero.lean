-- Prove2me | Theorems.hex_40.hex_3e.Thm_GroundTheory_Automorphic_MultiplicityOne_integrated_eq_zero_of_rconv_eq_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.integrated_eq_zero_of_rconv_eq_zero
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:07.996245+00:00
-- url     : https://prove2.me/theorems/403eca07-a0e6-5f99-aba5-febd85569701
-- title:
--   Multiplicity One: integrated eq zero of rconv eq zero
-- statement:
--   The Multiplicity One construction uses the integrated eq zero of rconv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L179-L188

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

theorem GroundTheory.Automorphic.MultiplicityOne.integrated_eq_zero_of_rconv_eq_zero {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)}
    {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ} (h : ∀ x, rconv Γ₁ μ f φ x = 0) :
    (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) φ = 0 := by sorry
