-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.continuous_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:59:47.551772+00:00
-- url     : https://prove2.me/submissions/d5b1bf8e-972b-4c7b-92cf-24943f776920

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_bd.hex_97.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_retract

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
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : normOneGL K n → ℂ} (hϕ : Continuous ϕ) : Continuous (lift ϕ) :=
  hϕ.comp continuous_retract
end GroundTheory.Automorphic.MultiplicityOne
