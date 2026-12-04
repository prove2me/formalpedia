-- Prove2me | Theorems.hex_2b.hex_f4.Thm_GroundTheory_Automorphic_MultiplicityOne_lift_mul_finEmb
-- name    : GroundTheory.Automorphic.MultiplicityOne.lift_mul_finEmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:09.841896+00:00
-- url     : https://prove2.me/theorems/2bf4f6a8-c787-5f9b-a129-5569599a6b7d
-- title:
--   Multiplicity One: lift mul fin Emb
-- statement:
--   The Multiplicity One construction uses the lift mul fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L102-L110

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

theorem GroundTheory.Automorphic.MultiplicityOne.lift_mul_finEmb {ϕ : normOneGL K n → ℂ} {U : Subgroup (AdelicGLn.integralFiniteGL K n)}
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (hϕ : ∀ u ∈ U, ∀ x, ϕ (x * finOne K n u) = ϕ x) (g : AdelicGLn.AdelicGL K n)
    (v : AdelicGLn.FiniteAdelicGL K n) (hv : v ∈ openSubgroupOf U hU) :
    lift ϕ (g * finEmb K n v) = lift ϕ g := by sorry
