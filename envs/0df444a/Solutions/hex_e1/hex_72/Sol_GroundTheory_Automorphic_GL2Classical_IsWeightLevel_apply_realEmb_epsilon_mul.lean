-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsWeightLevel.apply_realEmb_epsilon_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:04.914643+00:00
-- url     : https://prove2.me/submissions/1155b932-4233-4324-a2e4-9cd275b3f12a

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Theorems.hex_4e.hex_f2.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_apply_realEmb_mul_finiteDiagonal
import Theorems.hex_87.hex_4e.Thm_GroundTheory_Automorphic_GL2Classical_epsilon_inv
import Theorems.hex_ad.hex_9f.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_epsilon_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
namespace IsWeightLevel
theorem _root_.solution {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (y : GL (Fin 2) ℝ) : φ (realEmb (toReal epsilon * y)) = φ (realEmb y) := by
  have := hφ.apply_realEmb_mul_finiteDiagonal epsilon y
    (u := (finiteDiagonal ℚ 2 epsilon)⁻¹) (inv_mem (finiteDiagonal_epsilon_mem N))
  rw [mul_inv_cancel, map_one, mul_one] at this
  rw [this, ← map_inv, epsilon_inv]
end IsWeightLevel
end GroundTheory.Automorphic.GL2Classical
