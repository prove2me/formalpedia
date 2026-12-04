-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.integrableOn_whittakerOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:23.049986+00:00
-- url     : https://prove2.me/submissions/7919f295-b8b5-45f5-92ae-8260118e2c37

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Theorems.hex_c3.hex_c9.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_uOne
import Theorems.hex_8c.hex_9b.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_adelicChar_neg_supSum
import Theorems.hex_8e.hex_64.Thm_GroundTheory_Automorphic_FourierWhittaker_isCompact_closure_vecDomain
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
theorem _root_.solution {ϕ : normOneGL K n → ℂ} (hc : Continuous ϕ) (x : normOneGL K n) :
    IntegrableOn (fun X => ϕ (uOne X * x) * (GroundTheory.Global.adelicChar K (-supSum 0 X) : ℂ))
      (vecDomain K (Pos n)) (vecMeasure K (Pos n)) := by
  have hcont : Continuous fun X : Pos n → 𝔸[K] =>
      ϕ (uOne X * x) * (GroundTheory.Global.adelicChar K (-supSum 0 X) : ℂ) :=
    (hc.comp (continuous_uOne.mul continuous_const)).mul continuous_adelicChar_neg_supSum
  exact (hcont.continuousOn.integrableOn_compact isCompact_closure_vecDomain).mono_set subset_closure
end GroundTheory.Automorphic.MultiplicityOne
