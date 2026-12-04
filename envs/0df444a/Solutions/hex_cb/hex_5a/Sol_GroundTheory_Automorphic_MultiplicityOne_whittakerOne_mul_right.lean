-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.whittakerOne_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:21.859064+00:00
-- url     : https://prove2.me/submissions/1c09b572-cf70-428d-b626-507969932166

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
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (ϕ : normOneGL K n → ℂ) (x y : normOneGL K n) :
    whittakerOne (fun z => ϕ (z * y)) x = whittakerOne ϕ (x * y) := by
  unfold whittakerOne
  simp_rw [mul_assoc]
end GroundTheory.Automorphic.MultiplicityOne
