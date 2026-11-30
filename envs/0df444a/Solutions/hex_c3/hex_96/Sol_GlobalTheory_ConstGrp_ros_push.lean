-- Prove2me | solution 1 for GlobalTheory.ConstGrp.ros_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:08:50.090039+00:00
-- url     : https://prove2.me/submissions/a270282a-51e2-40f3-9287-ec95c5927748

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_19.hex_0b.Thm_GlobalTheory_ConstGrp_map_push
import Theorems.hex_bb.hex_9f.Thm_GlobalTheory_ConstGrp_push_act
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_ed.hex_57.Thm_GlobalTheory_EvenPull_pmaps_of_section
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left} (gp : IsGrpPullback G' G f F)
namespace GlobalTheory.ConstGrp
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme G') {L : LB G.left} {L' : LB G'.left} (hL : L.IsLB)
    (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} (hw : PGen w) {a b : G ⟶ G} {a' b' : G' ⟶ G'} [IsMonHom a'] [IsMonHom b']
    (ha : a'.left ≫ F = F ≫ a.left) (hb : b'.left ≫ F = F ≫ b.left)
    (u : LB.Gen (LB.LinComb L (rosatiφ G a b) rosatiε)) (hu : u.IsGen)
    (u₀ : LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ u (zero2 G)) (LB.oneGen L))
    (u' : LB.Gen (LB.LinComb L' (rosatiφ G' a' b') rosatiε)) (hu' : u'.IsGen)
    (u₀' : LB.Gen.Corr L' _ _ _ _ (LB.pullGen L' _ _ u' (zero2 G')) (LB.oneGen L'))
    {T : Over S'} (x y : T ⟶ G') {z : T.left}
    {J J'} (hJ : Good L z J) (hJ' : Good L' z J') (h : (T.left ⟶ G'.left) → (T.left.presheaf.stalk z)ˣ)
    (hh : ∀ q, h q = gw w q z (J (q ≫ F)) (J' q)) :
    val₂ u (T := Over.mk (T.hom ≫ f)) z J (pushHom gp T x) (pushHom gp T y) =
      (h ((x ≫ a') * y).left * (h (x ≫ a').left)⁻¹ * (h y.left)⁻¹ * (h (x * (y ≫ b')).left)⁻¹ * h x.left *
        h (y ≫ b').left) * val₂ u' z J' x y := by
  let U := lift (pushHom gp _ (fst G' G')) (pushHom gp _ (snd G' G'))
  have q : ∀ {T : Over S'} (x y : T ⟶ G'), (lift x y).left ≫ U.left =
      (lift (pushHom gp T x) (pushHom gp T y)).left := fun {T} x y => by
    have e : (Over.map f).map (lift x y) ≫ U = lift (pushHom gp T x) (pushHom gp T y) := by
      rw [comp_lift, map_push, map_push, lift_fst, lift_snd]
    exact congrArg (fun q => q.left) e
  have k : ∀ (p' : G' ⊗ G' ⟶ G') (p : G ⊗ G ⟶ G), pushHom gp _ p' = U ≫ p → p'.left ≫ F = U.left ≫ p.left :=
    fun p' p e => congrArg (fun q => q.left) e
  have u₁ : pushHom gp _ (fst G' G') = U ≫ fst G G := (lift_fst _ _).symm
  have u₂ : pushHom gp _ (snd G' G') = U ≫ snd G G := (lift_snd _ _).symm
  have u₃ : pushHom gp _ (fst G' G' ≫ a') = U ≫ fst G G ≫ a := by rw [push_act gp ha, u₁, Category.assoc]
  have u₄ : pushHom gp _ (snd G' G' ≫ b') = U ≫ snd G G ≫ b := by rw [push_act gp hb, u₂, Category.assoc]
  have hψ : ∀ i, rosatiφ G' a' b' i ≫ F = U.left ≫ rosatiφ G a b i := fun i => by
    fin_cases i
    · exact k _ _ ((map_mul _ _ _).trans ((congrArg₂ (· * ·) u₃ u₂).trans (MonObj.comp_mul _ _ _).symm))
    · exact k _ _ u₃
    · exact k _ _ u₂
    · exact k _ _ ((map_mul _ _ _).trans ((congrArg₂ (· * ·) u₁ u₄).trans (MonObj.comp_mul _ _ _).symm))
    · exact k _ _ u₁
    · exact k _ _ u₄
  let o : 𝟙_ (Over S') ⟶ G' := 1
  have H : PMaps w (rosatiφ G' a' b') (rosatiφ G a b) rosatiε u' u U.left :=
    EvenPull.pmaps_of_section hw hL hL' _ hψ _ hu' _ hu
      ((snd G' G').left ≫ G'.hom) (lift o o).left (by rw [Over.w]; exact Over.w _)
      (surj_comp (surj_snd hG hA _) (hG _ _ hA).2) fun y J J' hJ hJ' => by
        rw [q, map_one]
        have z₁ : (lift (1 : Over.mk ((𝟙_ (Over S')).hom ≫ f) ⟶ G) 1).left =
            (toUnit (Over.mk ((𝟙_ (Over S')).hom ≫ f))).left ≫ zero2 G := by
          rw [← Over.comp_left, comp_lift]; rfl
        have z₂ : (lift o o).left = 𝟙 _ ≫ zero2 G' := by simp [o, Hom.one_def]
        have e₁ := (congrArg (fun q => val u q y J) z₁).trans
          ((val_pull hJ _ _ _).symm.trans ((val_corr hJ u₀ _).trans (val_one _)))
        have e₃ : val₂ u' (T := 𝟙_ (Over S')) y J' o o = 1 := (congrArg (fun q => val u' q y J') z₂).trans
          ((val_pull hJ' _ _ _).symm.trans ((val_corr hJ' u₀' _).trans (val_one _)))
        have e₂ := prod_ros a' b' o o (fun q => gw w q y (J (q ≫ F)) (J' q))
        refine e₁.trans (Eq.trans ?_ (congrArg₂ (· * ·) e₂ e₃).symm)
        simp [o, MonObj.one_comp]
  have e := CubTransport.val_pmaps hψ H (lift x y).left hJ hJ'
  rw [q] at e
  obtain rfl : h = _ := funext hh
  exact e.trans (congrArg₂ (· * ·) (prod_ros a' b' x y (fun q => gw w q z (J (q ≫ F)) (J' q))) rfl)
end GlobalTheory.ConstGrp
