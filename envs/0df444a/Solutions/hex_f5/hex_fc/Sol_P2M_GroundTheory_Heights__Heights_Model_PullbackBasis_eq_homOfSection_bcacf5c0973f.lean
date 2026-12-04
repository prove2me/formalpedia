-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:42.626438+00:00
-- url     : https://prove2.me/submissions/f178c576-a22a-4c01-9ab6-c1bc1a723e8a

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_0e.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unitFn_eq_smul_e84c3d782c9a
import Theorems.hex_b1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_res_unitFn_one_7665ae66aaac
import Theorems.hex_0c.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_a1.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Model_app_map_apply_e9534398254a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution {N : X.Modules} (φ : structureModule X ⟶ N) {W : X.Opens} (hW : ⊤ ≤ W) :
    φ = homOfSection N hW (φ.app W (unitFn W 1)) := by
  refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun x => ?_
  have key : ∀ y : Γ(X, U), φ.app U (unitFn U y) =
      (homOfSection N hW (φ.app W (unitFn W 1))).app U (unitFn U y) := by
    intro y
    rw [homOfSection_app, ← app_map_apply, res_unitFn_one, unitFn_eq_smul,
      Scheme.Modules.Hom.app_smul]
  exact key x
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
