-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:37.499157+00:00
-- url     : https://prove2.me/submissions/44ced38b-5942-48dd-96b6-96f89ad8c66c

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_0c.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_homOfSection_app_f43ed8ff8b01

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
theorem _root_.solution (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) {n : ℕ}
    (t : Fin n → Γ(N, W)) (V : X.Opens) (r : Fin n → Γ(X, V)) :
    (basisHom N hW t).app V (freeSec V r) =
      ∑ i, r i • (N.presheaf.map (homOfLE (le_top.trans hW : V ≤ W)).op).hom (t i) := by
  rw [freeSec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, basisHom, biproduct.ι_desc,
    homOfSection_app]
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
