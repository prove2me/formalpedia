-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_sum_val_app__75b77dc68dd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:45:15.422266+00:00
-- url     : https://prove2.me/submissions/f640776b-30ad-4bee-ac81-fd0cc4d4e641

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
theorem _root_.solution {M N : SheafOfModules.{u} Y.ringCatSheaf} {κ : Type*} (s : Finset κ)
    (f : κ → (M ⟶ N)) (W : Y.Opens) (x : M.val.obj (op W)) :
    (∑ k ∈ s, f k).val.app (op W) x = ∑ k ∈ s, (f k).val.app (op W) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl
end GroundTheory.Arith.SchemeCoh
