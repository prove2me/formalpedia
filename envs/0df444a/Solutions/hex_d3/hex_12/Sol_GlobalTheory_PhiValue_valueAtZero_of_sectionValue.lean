-- Prove2me | solution 1 for GlobalTheory.PhiValue.valueAtZero_of_sectionValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:04:53.154861+00:00
-- url     : https://prove2.me/submissions/d667a0c9-6f81-4115-a29a-c9a24001adda

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_fam
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace GlobalTheory.PhiValue
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F] (k : ℕ) (α : D.toPre.X)
    (s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))) (x : F)
    (h : ∀ (z : (TF (R := V) F).left) (J), Good D.toPre.P.L z J →
      sval s (DegPre.zF D.toPre F).left z J = gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom x) *
        (val (Z := (TF (R := V) F).left) D.toPre.rigK (jFK (R := V) F) z J ^ k).val) :
    Val0 D F k α s x := by
  have hL := D.toPre.P.isLB
  have z₂ : DegPre.zF D.toPre F ≫ DegPre.prB D.toPre F = 1 := lift_snd _ _
  have a₂ : jFK (R := V) F ≫ (toUnit (TK V)).left ≫ eSec D.toPre.P.A = (1 : TF (R := V) F ⟶ D.toPre.P.A).left :=
    (Category.assoc _ _ _).symm
  obtain ⟨τ, hτ, vτ⟩ := exists_gen hL
    (φ' := fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) (ε' := DegPre.famε k)
    (fun U _ g => by
      rw [prod_fam D.toPre F (DegPre.zF D.toPre F) α k g, z₂, _root_.mul_one (cP _ _ _), mul_inv_cancel_right,
        Fintype.prod_unique, a₂, zpow_sub_one, inv_mul_cancel_right]
      exact congrArg _ (_root_.mul_one _))
    (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK k) (jFK (R := V) F))
    (DVR.pullGen_isGen _ _ _ _ (DVR.powGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ D.toPre.rig_gen _) k) _)
  refine ⟨τ, hτ, corr_of_val hL fun y J hJ => vτ _ _ y J hJ, fun j => fn_ext fun y hy => ?_⟩
  choose I hI using fun χ : (TF (R := V) F).left ⟶ D.toPre.P.A.left => Geo.Tor.exists_chart hL (χ y)
  have hI' : Good D.toPre.P.L y I := hI
  have hy' : (DegPre.zF D.toPre F).left y ∈ LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j :=
    Set.mem_iInter.2 fun i => Set.mem_iInter.1 hy i
  have T0 := sec_trans s (DegPre.zF D.toPre F).left y hy' (hI'.mem _ _)
  have T1 := gen_trans hτ (𝟙 _) y (j := j) hy (hI'.mem _ (𝟙 _))
  have T2 : val τ (𝟙 _) y I = val (Z := (TF (R := V) F).left) D.toPre.rigK (jFK (R := V) F) y I ^ k := by
    rw [vτ _ _ y I hI', val_pull hI', Category.id_comp]
    exact map_pow _ _ _
  have T3 : Geo.Tor.trF (fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) (DegPre.famε k) (𝟙 _) y j
      (fun i => I (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)) =
      Geo.Tor.trF (DegPre.famφ D.toPre F α) (DegPre.famε k) (DegPre.zF D.toPre F).left y j
        (fun i => I ((DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    show gm (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) y
      (D.toPre.P.L.U (j i) ⊓ D.toPre.P.L.U (I (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i)))
      (D.toPre.P.L.g (j i) (I (𝟙 _ ≫ (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i))) ^ _ = _
    rw [Category.id_comp]
  refine ((gs_res _ y _ hy _).trans ((gs_pull (𝟙 _) (DegPre.zF D.toPre F).left y _ hy' _).trans ?_)).trans
    ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) (gs_res _ y le_top hy _)
      ((gs_unit _ y _ hy _).trans (congrArg Units.val T1)))).symm
  rw [Category.id_comp, T3]
  refine T0.trans ?_
  have T4 := h y I hI'
  rw [← T2] at T4
  refine (congrArg (_ * ·) T4).trans ?_
  rw [Units.val_mul]
  exact mul_left_comm _ _ _
end GlobalTheory.PhiValue
