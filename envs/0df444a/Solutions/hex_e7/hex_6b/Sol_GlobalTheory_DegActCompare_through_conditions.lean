-- Prove2me | solution 1 for GlobalTheory.DegActCompare.through_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:12.912156+00:00
-- url     : https://prove2.me/submissions/6af8513d-f6c6-44de-915a-6e286c5e5485

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O] {D : DegPre R} [Module O D.X]
namespace GlobalTheory.DegActCompare
theorem _root_.solution (oa : D.OAct O) (w : O)
    (u : LB.Gen (LB.LinComb D.P.L (K := Fin 4)
      ![(padd D.P.A (𝟙 _) (oa.onB.act w)).left, 𝟙 D.P.A.left, (oa.onB.act w).left,
        (toUnit D.P.A ≫ η[D.P.A]).left] ![1, -2, -1, 2]))
    (v : LB.Gen (LB.LinComb D.P.L (TorusGraphMaps.graphφ D.P.A (oa.onB.act w)) TorusGraphMaps.graphε))
    (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J →
      val u r z J = val v r z J * rigVal D (r ≫ D.P.A.hom) z J) :
    (LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (eSec D.P.A)) (LB.oneGen D.P.L) ↔
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ v (eSec D.P.A)) (LB.invGen D.P.L _ _ D.rig)) ∧
    ∀ y, (LB.Gen.Corr D.P.L _ _ _ _
        (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ u (D.xK y)))
        (LB.mulGen D.P.L _ _ _ _ (D.psi y) D.rigK) ↔
      LB.Gen.Corr D.P.L _ _ _ _
        (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ v (D.xK y))) (D.psi y)) := by
  constructor
  · have e : ∀ z J, Good D.P.L z J → val (LB.pullGen D.P.L _ _ u (eSec D.P.A)) (𝟙 _) z J =
        val (LB.pullGen D.P.L _ _ v (eSec D.P.A)) (𝟙 _) z J *
          rigVal D (Z := (𝟙_ (Over (Spec (CommRingCat.of R)))).left) (𝟙 _) z J := fun z J hJ => by
      have e₀ : (𝟙 _ ≫ eSec D.P.A) ≫ D.P.A.hom = 𝟙 _ := by
        rw [Category.id_comp]; exact Over.w η[D.P.A]
      rw [val_pull hJ, val_pull hJ, h _ _ z J hJ, e₀]
    constructor
    · intro c
      refine corr_of_val D.P.isLB fun z J hJ => ?_
      have a := (e z J hJ).symm.trans ((val_corr hJ c _).trans (val_one _))
      exact (eq_inv_of_mul_eq_one_left a).trans (val_inv _ _).symm
    · intro c
      refine corr_of_val D.P.isLB fun z J hJ => ?_
      have a := (val_corr hJ c (𝟙 _)).trans (val_inv _ _)
      exact (e z J hJ).trans (((congrArg (· * _) a).trans (inv_mul_cancel _)).trans (val_one _).symm)
  · intro y
    have e : ∀ z J, Good D.P.L z J →
        val (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ u (D.xK y))) (𝟙 _) z J =
          val (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ v (D.xK y))) (𝟙 _) z J *
            rigVal D (𝟙 _ ≫ (toUnit (TK R)).left) z J ∧
        val (LB.mulGen D.P.L _ _ _ _ (D.psi y) D.rigK) (𝟙 _) z J =
          val (D.psi y) (𝟙 _) z J * rigVal D (𝟙 _ ≫ (toUnit (TK R)).left) z J := fun z J hJ => by
      have e₀ : (𝟙 _ ≫ D.xK y) ≫ D.P.A.hom = 𝟙 _ ≫ (toUnit (TK R)).left := by
        rw [Category.id_comp, Category.id_comp]; exact Over.w (toUnit (TK R) ≫ D.c y)
      constructor
      · rw [val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, h _ _ z J hJ, e₀, _root_.mul_assoc]
      · exact (val_mul hJ _ _ _).trans (congrArg (_ * ·) (val_pull hJ _ _ _))
    constructor
    · intro c
      refine corr_of_val D.P.isLB fun z J hJ => ?_
      exact mul_right_cancel ((e z J hJ).1.symm.trans ((val_corr hJ c _).trans (e z J hJ).2))
    · intro c
      refine corr_of_val D.P.isLB fun z J hJ => ?_
      exact (e z J hJ).1.trans ((congrArg (· * _) (val_corr hJ c _)).trans (e z J hJ).2.symm)
end GlobalTheory.DegActCompare
