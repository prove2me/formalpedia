-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:04:49.405369+00:00
-- url     : https://prove2.me/submissions/68309f32-0798-41be-a1d0-e3d8cd50437a

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {F G : X.Modules} (φ : F ⟶ G)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [IsLocallyNoetherian X] (hF : IsCoherent F) [G.IsQuasicoherent] :
    IsCoherent (kernel φ) := by
  have := hF.1
  refine ⟨isQuasicoherent_kernel φ, fun U hU => ?_⟩
  have := hF.2 U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let ι' : Γ(kernel φ, U) →ₗ[Γ(X, U)] Γ(F, U) :=
    { toFun := (kernel.ι φ).app U
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul _ }
  exact Module.Finite.of_injective ι' (kernel_ι_app_injective φ U)
end GroundTheory.Arith.SchemeCoh
