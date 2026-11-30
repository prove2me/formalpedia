-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.grMat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:56:15.118546+00:00
-- url     : https://prove2.me/submissions/9f1a4eb1-1c2c-4d1b-a45c-b7c8e2388ed6

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_6b.hex_19.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_inv_val_eq_pow
import Theorems.hex_b3.hex_c6.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_mul
import Theorems.hex_7e.hex_1d.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
variable {O : Type} [CommRing O] [Algebra O R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution [Finite R] {z : GL (Fin 3) R} (hz : GrMat 𝒜 z.val) : GrMat 𝒜 (z⁻¹).val := by
  obtain ⟨k, hk⟩ := inv_val_eq_pow z
  rw [hk]
  clear hk
  induction k with
  | zero => rw [pow_zero]; exact grMat_one 𝒜
  | succ k ih => rw [pow_succ]; exact grMat_mul 𝒜 ih hz
end UpperTheory.V.UnitaryThreeInertia.TorStep
