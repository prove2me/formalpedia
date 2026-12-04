-- Prove2me | Theorems.hex_2b.hex_33.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOne_eq_whittaker_lift
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOne_eq_whittaker_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:10.131011+00:00
-- url     : https://prove2.me/theorems/2b338dce-0f41-540c-8b15-898efa6be174
-- title:
--   Multiplicity One: whittaker One eq whittaker lift
-- statement:
--   The Multiplicity One construction uses the whittaker One eq whittaker lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Functional.lean#L20-L22

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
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
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOne_eq_whittaker_lift (ϕ : normOneGL K n → ℂ) (x : normOneGL K n) :
    whittakerOne ϕ x = whittaker (lift ϕ) (x : AdelicGLn.AdelicGL K n) := by sorry
