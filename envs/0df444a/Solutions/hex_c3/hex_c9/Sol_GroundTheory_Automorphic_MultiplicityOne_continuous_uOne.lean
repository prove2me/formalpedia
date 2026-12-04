-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.continuous_uOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:48:47.009769+00:00
-- url     : https://prove2.me/submissions/a2145043-c149-4988-9e1f-87130496358b

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Theorems.hex_25.hex_28.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_uGL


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
theorem _root_.solution : Continuous (uOne (K := K) (n := n)) :=
  continuous_induced_rng.2 continuous_uGL
end GroundTheory.Automorphic.MultiplicityOne
