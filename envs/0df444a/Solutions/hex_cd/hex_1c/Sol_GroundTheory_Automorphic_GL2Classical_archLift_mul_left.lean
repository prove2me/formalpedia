-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.archLift_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:46.499132+00:00
-- url     : https://prove2.me/submissions/354e4a58-21f2-4c27-97a6-113b67a37ea9

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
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
theorem _root_.solution (f : ℍ → ℂ) {δ y : GL (Fin 2) ℝ} (hδ : 0 < δ.det.val) (hy : 0 < y.det.val) :
    (δ.det.val : ℂ) ^ (k - 1) * archLift k f (δ * y) =
      (Real.sqrt δ.det.val : ℂ) ^ k * archLift k (f ∣[k] δ) y := by
  rw [archLift, archLift, slash_apply, σ_of_det_pos hδ, abs_of_pos hδ, map_mul, Units.val_mul,
    Real.sqrt_mul hδ.le, Complex.ofReal_mul, mul_zpow, mul_smul, denom_mul_of_det_pos _ hy, mul_zpow]
  ring
end GroundTheory.Automorphic.GL2Classical
