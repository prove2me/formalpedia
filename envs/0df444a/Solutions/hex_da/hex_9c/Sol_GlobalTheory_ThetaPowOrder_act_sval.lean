-- Prove2me | solution 1 for GlobalTheory.ThetaPowOrder.act_sval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:21:06.17801+00:00
-- url     : https://prove2.me/submissions/ae2d57fd-4c43-44ff-a205-71eae1424b35

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
private theorem mem_wchart_of_good {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    r z ∈ L.wchart φ (fun k => J (r ≫ φ k)) := by
  unfold LB.wchart
  simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage]
  intro k
  simpa using hJ (r ≫ φ k)
private theorem sval_lPow_eq_of_index_eq {L : LB A.left} {k : ℤ} {T : Over S} (s : LB.Sec (LPow A L k T)) {Z : Scheme.{0}}
    (p : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.ι) (c : L.ι) (hc : J (p ≫ (snd T A).left) = c) :
    sval (L := L) s p z J = gs p z (L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => c)) (s.f (fun _ => c)) := by
  subst hc
  rfl
variable {A}
end GlobalTheory.ThetaPowOrder
namespace GlobalTheory
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable {A}
namespace GlobalTheory.ThetaPowOrder
theorem _root_.solution {L : LB A.left} {k : ℤ} {T : Over S} {θ : ThetaGrp A L k T} {s s' : LB.Sec (LPow A L k T)}
    (h : IsActOf A L k θ s s') {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J : (Z ⟶ A.left) → L.ι}
    (hJ : Good L z J) :
    sval (L := L) s' r z J = (val (L := L) θ.φ r z J).val * sval (L := L) s (r ≫ (translT A θ.pt).left) z J := by
  have hpt : (translT A θ.pt).left ≫ (snd T A).left = (translPt A θ.pt).left := by
    rw [← Over.comp_left]
    unfold translT
    rw [lift_snd]
  have e : J ((r ≫ (translT A θ.pt).left) ≫ (snd T A).left) =
      J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] 1) := by
    rw [Category.assoc, hpt]
    rfl
  rw [sval_lPow_eq_of_index_eq A s (r ≫ (translT A θ.pt).left) z J _ e]
  unfold IsActOf IsTwistPull at h
  have hj := h (fun i => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] i))
  have m := mem_wchart_of_good L ![(snd T A).left, (translPt A θ.pt).left] r z hJ
  have m0 := mem_wchart_of_good L (fun _ : Fin 1 => (snd T A).left) r z hJ
  have m1 : (r ≫ (translT A θ.pt).left) z ∈ L.wchart (fun _ : Fin 1 => (snd T A).left)
      (fun _ => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] 1)) := by
    rw [← e]
    exact mem_wchart_of_good L (fun _ : Fin 1 => (snd T A).left) (r ≫ (translT A θ.pt).left) z hJ
  have key := congrArg (fun x => ((T ⊗ A).left.presheaf.germ _ (r z) m).hom x) hj
  simp only at key
  erw [TopCat.Presheaf.germ_res_apply, map_mul, TopCat.Presheaf.germ_res_apply] at key
  have key2 := congrArg (r.stalkMap z).hom key
  simp only [map_mul, Scheme.Hom.germ_stalkMap_apply] at key2
  erw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply] at key2
  unfold sval val gs gm
  simp only [m0, m, m1, ↓reduceDIte]
  simp only [Scheme.Hom.comp_app, Scheme.Hom.comp_preimage, CommRingCat.hom_comp]
  convert key2 using 1
  · rfl
  · erw [Units.coe_map]
    rfl
end GlobalTheory.ThetaPowOrder
