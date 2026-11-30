-- Prove2me | solution 1 for UnitaryThetaMoves.movHom_inv_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:24.566651+00:00
-- url     : https://prove2.me/submissions/37ac5010-e5ba-4433-b082-ebba4867fb28

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_13.hex_5d.Thm_UnitaryThetaMoves_movHom_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix
namespace UnitaryThetaMoves
theorem _root_.solution {K : Type*} [Field K] {N N' : ℕ} (k : GL (Fin N) K) (k' : GL (Fin N') K) :
    Function.Injective (movHom K k⁻¹ k'⁻¹) := by
  intro x y hxy
  have h := congrArg (movHom K k⁻¹⁻¹ k'⁻¹⁻¹) hxy
  rwa [movHom_inv_apply, movHom_inv_apply] at h
end UnitaryThetaMoves
