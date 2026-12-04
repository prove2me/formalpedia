-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ELL.j_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:40:29.503058+00:00
-- url     : https://prove2.me/submissions/3ec31fd1-51c8-4018-9853-e67a2c8b396c

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Theorems.hex_da.hex_61.Thm_GroundTheory_Global_Elliptic_ELL_map_toEll
import Theorems.hex_19.hex_31.Thm_GroundTheory_Global_Elliptic_ELL_j_toEll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global.Elliptic
namespace ELL
theorem _root_.solution (σ : ℂ ≃+* ℂ) (x : ELL K) : ELL.j (ELL.map σ x) = σ (ELL.j x) := by
  obtain ⟨E, rfl⟩ := ELL.exists_eq x
  rw [ELL.map_toEll, ELL.j_toEll, ELL.j_toEll]
  exact map_j E.curve (σ : ℂ →+* ℂ)
end ELL
end GroundTheory.Global.Elliptic
