-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.appLE_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:26.725235+00:00
-- url     : https://prove2.me/submissions/57f50c66-7c5a-4ef1-bd33-6bed615cbddf

import Definitions.hex_1d.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenLevel
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_89.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution {X Y Z : Scheme.{0}} (i0 : X ⟶ Y) (m : Y ⟶ Z) (m' : X ⟶ Z) (h : i0 ≫ m = m')
    {V1 : Y.Opens} {V0 : X.Opens} (hV : V0 ≤ i0 ⁻¹ᵁ V1) {W : Z.Opens} (h1 : V1 ≤ m ⁻¹ᵁ W)
    (h0 : V0 ≤ m' ⁻¹ᵁ W) (x : Γ(Z, W)) :
    (i0.appLE V1 V0 hV) ((Y.presheaf.map (homOfLE h1).op).hom ((m.app W).hom x)) =
      (X.presheaf.map (homOfLE h0).op).hom ((m'.app W).hom x) := by
  subst h
  have e1 : m.app W ≫ Y.presheaf.map (homOfLE h1).op = m.appLE W V1 h1 := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  have e2 : (i0 ≫ m).app W ≫ X.presheaf.map (homOfLE h0).op = (i0 ≫ m).appLE W V0 h0 := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  calc (i0.appLE V1 V0 hV) ((Y.presheaf.map (homOfLE h1).op).hom ((m.app W).hom x))
      = ((m.app W ≫ Y.presheaf.map (homOfLE h1).op) ≫ i0.appLE V1 V0 hV).hom x := rfl
    _ = ((i0 ≫ m).appLE W V0 h0).hom x := by rw [e1, Scheme.Hom.appLE_comp_appLE]
    _ = ((i0 ≫ m).app W ≫ X.presheaf.map (homOfLE h0).op).hom x := by rw [e2]
    _ = _ := rfl
end ReciprocityTheory.ChartRestriction.G.DVR.TG
