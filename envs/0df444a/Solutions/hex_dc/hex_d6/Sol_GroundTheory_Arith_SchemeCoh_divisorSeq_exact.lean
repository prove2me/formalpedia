-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorSeq_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:58.670887+00:00
-- url     : https://prove2.me/submissions/78844256-6bef-47f3-9fd9-31e6482375cb

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : (divisorSeq D).Exact := by
  refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u})
    (X := X.toTopCat) (divisorSeq D)).mpr fun x => ?_
  rw [ShortComplex.ab_exact_iff]
  intro s hs
  obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (constSheaf X).obj s
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constToQuot D).hom
    (TopCat.Presheaf.germ (constSheaf X).obj U x hxU t) = 0 at hs
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hs
  have hs' := hs.trans
    (map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ (quotSheaf D).obj U x hxU))).symm
  obtain ⟨W, hxW, iU, iV, heq⟩ := TopCat.Presheaf.germ_eq _ x hxU hxU _ _ hs'
  have hW : ∀ z : W, t.1 ⟨z.1, iU.le z.2⟩ ∈ pointSubgroup D z.1 := by
    intro z
    have := congrArg (fun a => (show quotSections D W from a).1 z) heq
    change (QuotientAddGroup.mk (t.1 ⟨z.1, iU.le z.2⟩) :
      X.functionField ⧸ pointSubgroup D z.1) = 0 at this
    exact (QuotientAddGroup.eq_zero_iff _).mp this
  let s' : divisorSections D W :=
    ⟨fun z => t.1 ⟨z.1, iU.le z.2⟩, constPredicate.res iU t.1 t.2,
      fun y hy => (mem_pointSubgroup_iff D y.1 _).mp (hW y) hy⟩
  let s'' : ToType ((modulesAb (divisorSheaf D)).obj.obj (op W)) := s'
  refine ⟨TopCat.Presheaf.germ (modulesAb (divisorSheaf D)).obj W x hxW s'', ?_⟩
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (divisorToConst D).hom
    (TopCat.Presheaf.germ (modulesAb (divisorSheaf D)).obj W x hxW s'') = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← TopCat.Presheaf.germ_res_apply (constSheaf X).obj iU x hxW t]
  rfl
end GroundTheory.Arith.SchemeCoh
