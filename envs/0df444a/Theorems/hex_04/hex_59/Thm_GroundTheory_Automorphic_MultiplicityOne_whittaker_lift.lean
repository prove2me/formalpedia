-- Prove2me | Theorems.hex_04.hex_59.Thm_GroundTheory_Automorphic_MultiplicityOne_whittaker_lift
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittaker_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:39.753365+00:00
-- url     : https://prove2.me/theorems/0459ada3-2275-5ff6-8518-b679ac420894
-- title:
--   Multiplicity One: whittaker lift
-- statement:
--   The Multiplicity One construction uses the whittaker lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L128-L133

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

theorem GroundTheory.Automorphic.MultiplicityOne.whittaker_lift (ϕ : normOneGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) :
    whittaker (lift ϕ) g = whittakerOne ϕ (retract g) := by sorry
