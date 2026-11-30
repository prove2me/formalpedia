-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.sections_val_eq_resF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:34:37.781811+00:00
-- url     : https://prove2.me/submissions/17b7cf11-7908-4625-af26-f1b3e78177ce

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
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : Y.Modules) (s : F.sections) (W : Y.Opens) :
    (show Γ(F, W) from s.val (op W)) = resF F (le_top : W ≤ ⊤) (show Γ(F, ⊤) from s.val (op ⊤)) :=
  (s.property (homOfLE (le_top : W ≤ ⊤)).op).symm
end GroundTheory.Arith.SchemeCoh
