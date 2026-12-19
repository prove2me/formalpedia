-- Prove2me | solution 1 for UpperTheory.V.Fb.isStable_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:52.352265+00:00
-- url     : https://prove2.me/submissions/d963f756-e2be-4fd1-ab9f-ec4f4144ea97

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution : TR.IsStable (LinearMap.range (ofCusp E a)) := by
  rintro o _ ⟨ψ, rfl⟩
  cases o with
  | fin k => exact ⟨_, ofCusp_τ k ψ⟩
  | cpt k => exact ⟨_, ofCusp_σ k ψ⟩
  | lie X => exact ⟨_, ofCusp_ρ X ψ⟩
end UpperTheory.V.Fb
