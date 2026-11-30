-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.hasModerateGrowth_liftEquiv_cuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:49.78257+00:00
-- url     : https://prove2.me/submissions/eb7a3f62-8958-444a-88d6-86ad1c35e45b

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Theorems.hex_59.hex_f1.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_liftEquiv_cuspForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    HasModerateGrowth (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) := by
  obtain ⟨C, hC⟩ := exists_bound_liftEquiv_cuspForm f
  exact ⟨C, 0, fun g => by rw [pow_zero, mul_one]; exact hC g⟩
end GroundTheory.Automorphic.GL2Classical
