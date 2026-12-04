-- Prove2me | solution 1 for GlobalTheory.ThetaNu.isActOf_of_sval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:07.762156+00:00
-- url     : https://prove2.me/submissions/415863c9-2e67-4b1f-b863-165b12e83831

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good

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
namespace GlobalTheory.ThetaNu
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
private theorem units_mul_eq_mul_of_eq_mul {R : Type*} [CommRing R] (a b c : Rˣ) (x y : R) (h : x = y * c) :
    (a : R) * x = ((a * b⁻¹ * c : Rˣ) : R) * ((b : R) * y) := by
  rw [h, Units.val_mul, Units.val_mul]
  have hb : ((b⁻¹ : Rˣ) : R) * b = 1 := Units.inv_mul b
  linear_combination (-((a : R) * c * y)) * hb
end GlobalTheory.ThetaNu
namespace GlobalTheory
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaNu
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.ThetaNu
theorem _root_.solution {L : LB A.left} (hL : L.IsLB) {k : ℤ} {T : Over S} {θ : ThetaGrp A L k T}
    {s s' : LB.Sec (LPow A L k T)}
    (h : ∀ y J, Good L y J → sval (L := L) s' (𝟙 _) y J =
      sval (L := L) s (𝟙 _ ≫ (translT A θ.pt).left) y J * (val (L := L) θ.φ (𝟙 _) y J).val) :
    IsActOf A L k θ s s' := by
  have hcomp : (translT A θ.pt).left ≫ (snd T A).left = (translPt A θ.pt).left := by
    rw [← Over.comp_left]
    unfold translT
    simp
  intro j
  refine fn_ext fun x hx => ?_
  obtain ⟨J, hJ, -⟩ := exists_good L hL x (K := Empty) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    (fun e => e.elim)
  have hx0 : x ∈ L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => j 0) :=
    Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hx 0
  have hx1 : (𝟙 _ ≫ (translT A θ.pt).left) x ∈ L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => j 1) := by
    refine Set.mem_iInter.2 fun _ => ?_
    have h1 := Set.mem_iInter.1 hx 1
    simpa [← hcomp] using h1
  have e1 := sec_trans s' (𝟙 _) x hx0 (hJ.mem _ (𝟙 _))
  have e2 := sec_trans s (𝟙 _ ≫ (translT A θ.pt).left) x hx1 (hJ.mem _ _)
  have e3 := gen_trans θ.isGen (𝟙 _) x hx (hJ.mem _ (𝟙 _))
  have key := h x J hJ
  unfold sval val at key
  refine (gs_res (𝟙 _) x _ hx _).trans (e1.trans ?_)
  refine Eq.trans ?_ (gs_mul (𝟙 _) x _ hx _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· * ·) (gs_unit (𝟙 _) x _ hx _)
    ((gs_res (𝟙 _) x _ hx _).trans (gs_pull _ _ x _ hx1 _))).symm
  rw [e2, e3]
  have htr : trF ![(snd T A).left, (translPt A θ.pt).left] ![k, -k] (𝟙 _) x j
        (fun i => J (𝟙 _ ≫ ![(snd T A).left, (translPt A θ.pt).left] i)) =
      trF (fun _ : Fin 1 => (snd T A).left) (fun _ => k) (𝟙 _) x (fun _ => j 0) (fun _ => J (𝟙 _ ≫ (snd T A).left)) *
        (trF (fun _ : Fin 1 => (snd T A).left) (fun _ => k) (𝟙 _ ≫ (translT A θ.pt).left) x (fun _ => j 1)
          (fun _ => J ((𝟙 _ ≫ (translT A θ.pt).left) ≫ (snd T A).left)))⁻¹ := by
    simp only [trF, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, Category.assoc, hcomp]
    rw [show J ((𝟙 _ ≫ (translT A θ.pt).left) ≫ (snd T A).left) = J (𝟙 _ ≫ (translPt A θ.pt).left) by
      rw [Category.assoc, hcomp]]
    rfl
  rw [htr]
  exact units_mul_eq_mul_of_eq_mul _ _ _ _ _ key
end GlobalTheory.ThetaNu
