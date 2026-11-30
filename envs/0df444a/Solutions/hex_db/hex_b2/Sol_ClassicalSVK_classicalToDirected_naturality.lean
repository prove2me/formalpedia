-- Prove2me | solution 1 for ClassicalSVK.classicalToDirected_naturality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:55:35.923215+00:00
-- url     : https://prove2.me/submissions/ed409136-ffc5-4084-bc7b-a397163c0617

import Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality
import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_12
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_13
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_14
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
namespace ClassicalSVK
theorem _root_.solution (f : dTopCat.of X ⟶ dTopCat.of Y) :
    (CategoryTheory.Grpd.forgetToCat.map
        (FundamentalGroupoid.fundamentalGroupoidFunctor.map
          (TopCat.ofHom f.toContinuousMap))).toFunctor ⋙
      classicalToDirected (X := Y) =
      classicalToDirected (X := X) ⋙
        (FundamentalCategory.fundamentalCategoryFunctor.map f).toFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y q
  change pathClassToDirectedClass (q.map f.toContinuousMap) ≍
    Dipath.Dihomotopic.Quotient.mapFn (pathClassToDirectedClass q) f
  refine Quotient.inductionOn q ?_
  intro p
  change (⟦pathToDipath (p.map f.toContinuousMap.continuous)⟧ : Dipath.Dihomotopic.Quotient _ _) ≍
    ⟦(pathToDipath p).map f⟧
  have hp : pathToDipath (p.map f.toContinuousMap.continuous) = (pathToDipath p).map f := by
    apply Dipath.ext
    funext t
    rfl
  rw [hp]
  rfl
end ClassicalSVK
