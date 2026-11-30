-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.smul_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:02.497096+00:00
-- url     : https://prove2.me/submissions/0f5b82d4-1e87-4d15-abbe-9be8c74c61bb

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) {U : Y.Opens} (r : Γ(Y, U))
    (m : Γ((Scheme.Modules.pushforward i).obj F, U)) :
    r • m = (i.app U r • (show Γ(F, i ⁻¹ᵁ U) from m) : Γ(F, i ⁻¹ᵁ U)) := rfl
end GroundTheory.Arith.SchemeCoh
