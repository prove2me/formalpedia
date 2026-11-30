-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.exists_gtPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:12.57082+00:00
-- url     : https://prove2.me/submissions/59d03f3c-11fc-4866-bf6d-418732a388d5

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_a6.hex_60.Thm_GlobalTheory_ArcSpecialise_val_scale
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_ArcSpecialise_prod_gtT
import Theorems.hex_90.hex_9d.Thm_P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_79.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubeMap_comp_proj_three
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
variable {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution (hG : GlobalFnsSt) (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ)
    {w : LB.Iso D'.P.L (D.P.L.pull Φ)} (hw : w.IsGen) {e : D.X ≃+ D'.X}
    (hc : ∀ y, (D'.c (e y)).left ≫ Φ = spMap f ≫ (D.c y).left) (g₀ : GtPtF D F) (T : Over (Sp R'))
    (h : T.left ⟶ Sp F) (hh : T.hom ≫ spMap f = h ≫ (TF (R := R) F).hom) (u : D.X → Γ(T.left, ⊤)ˣ)
    (hu : ∀ a b, u (a + b) = u a * u b) :
    ∃ g : GtPt D' T, g.b.left ≫ Φ = h ≫ g₀.b.left ∧ ∀ χ χ', e χ = χ' →
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
        gm r z ⊤ (u χ) * val (g₀.s χ) (r ≫ h) z J =
          (∏ i, om w z J J' (r ≫ DegPre.gtφT D' T g.b χ' i) ^ DegPre.gtε i) * val (g.s χ') r z J' := by
  let b : T ⟶ D'.P.A := Over.homMk (gp.1.lift (h ≫ g₀.b.left) T.hom (by rw [Category.assoc, Over.w, hh]))
    (gp.1.lift_snd _ _ _)
  have hb : b.left ≫ Φ = h ≫ g₀.b.left := gp.1.lift_fst _ _ _
  have u0 : u 0 = 1 := mul_eq_left.1 ((hu 0 0).symm.trans (congrArg u (add_zero 0)))
  have ex : ∀ χ', ∃ s : LB.Gen (LB.LinComb D'.P.L (DegPre.gtφT D' T b χ') DegPre.gtε), s.IsGen ∧ ∀ χ, e χ = χ' →
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
        gm r z ⊤ (u χ) * val (g₀.s χ) (r ≫ h) z J =
          (∏ i, om w z J J' (r ≫ DegPre.gtφT D' T b χ' i) ^ DegPre.gtε i) * val s r z J' := by
    intro χ'
    obtain ⟨χ, rfl⟩ := e.surjective χ'
    obtain ⟨a, ha, va⟩ := exists_down_om hw D.P.isLB D'.P.isLB (Y := (TF (R := R) F).left) h
      (gtφT_push gp (hc χ) (T := TF (R := R) F) h hb) (g₀.s χ) (g₀.isGen χ)
    refine ⟨scaleGen (u χ) a, scaleGen_isGen _ _ ha, fun χ₁ h₁ Z r z J J' hJ hJ' => ?_⟩
    obtain rfl := e.injective h₁
    rw [val_scale _ _ _ hJ', mul_left_comm]
    exact congrArg₂ (· * ·) rfl (va Z r z J J' hJ hJ')
  choose s hs vs using ex
  have vs' : ∀ χ (y : T.left) J J', Good D.P.L y J → Good D'.P.L y J' →
      gm (𝟙 _) y ⊤ (u χ) * val (g₀.s χ) h y J = (om w y J J' (cP D' _ (e χ) * b).left)⁻¹ *
        om w y J J' (cP D' _ (e χ)).left * om w y J J' b.left * (om w y J J' (1 : T ⟶ D'.P.A).left)⁻¹ *
        val (s (e χ)) (𝟙 _) y J' := fun χ y J J' hJ hJ' => by
    have v := vs _ χ rfl _ (𝟙 _) y J J' hJ hJ'
    simp only [Category.id_comp] at v
    exact v.trans (congrArg₂ (· * ·) (prod_gtT b (e χ) (om w y J J')) rfl)
  refine ⟨⟨b, s, hs, corr_of_val D'.P.isLB fun y J' hJ' => ?_, fun χ χ' => corr_of_val D'.P.isLB fun y J' hJ' => ?_⟩,
    hb, fun χ χ' h => vs χ' χ h⟩
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
    have z : val (g₀.s 0) h y J = 1 := (val_corr hJ g₀.s_zero _).trans (val_one _)
    have v := vs' 0 y J J' hJ hJ'
    rw [z, u0, map_one, _root_.mul_one, map_zero e, cPoint_zero, _root_.one_mul] at v
    rw [val_one]
    apply Additive.ofMul.injective
    have e' := congrArg Additive.ofMul v
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at e' ⊢
    linear_combination (norm := abel) -e'
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
    obtain ⟨χ, rfl⟩ := e.surjective χ
    obtain ⟨χ', rfl⟩ := e.surjective χ'
    let σ : Over.mk (T.hom ≫ spMap f) ⟶ TF (R := R) F := Over.homMk h hh.symm
    have e₀ := gt_mul σ hJ g₀ χ χ'
    have c := cub_push hG gp ((isGen_iff w).1 hw) (T' := T) hJ hJ' (cP D' _ (e χ)) (cP D' _ (e χ')) b
    have pc : ∀ x, (cP D' T (e x)).left ≫ Φ = (cP D (Over.mk (T.hom ≫ spMap f)) x).left := fun x => by
      show (T.hom ≫ (D'.c (e x)).left) ≫ Φ = (T.hom ≫ spMap f) ≫ (D.c x).left
      rw [Category.assoc, hc, Category.assoc]
    have q : (lift (cP D' T (e χ)) (lift (cP D' T (e χ')) b)).left ≫ (cubeMapOf gp).F3 =
        (lift (cP D (Over.mk (T.hom ≫ spMap f)) χ) (lift (cP D _ χ') (σ ≫ g₀.b))).left := hom_ext_triple _ fun i => by
      rw [Category.assoc, cubeMap_comp_proj_three, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
      fin_cases i
      · simp only [x3]; simpa using (show _ ≫ (cubeMapOf gp).F = _ from pc χ)
      · simp only [x3]; simpa using (show _ ≫ (cubeMapOf gp).F = _ from pc χ')
      · simp only [x3]; simpa using (show _ ≫ (cubeMapOf gp).F = σ.left ≫ _ from hb)
    rw [q] at c
    have c' := c.trans (congrArg₂ (· * ·) (prod_cub (cP D' _ (e χ)) (cP D' _ (e χ')) b (om w y J J')) rfl)
    have e₁ : val (g₀.s (χ + χ')) h y J * _ = val (g₀.s χ) h y J * val (g₀.s χ') h y J :=
      (congrArg₂ (· * ·) rfl c'.symm).trans e₀
    have k := val_cub D'.cub (𝟙 T) hJ' (cP D' _ (e χ)) (cP D' _ (e χ')) b
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at k
    refine (val_mul hJ' _ _ _).trans (((congrArg₂ (· * ·) rfl k).trans ?_).trans (val_mul hJ' _ _ _).symm)
    have v₁ := vs' χ y J J' hJ hJ'
    have v₂ := vs' χ' y J J' hJ hJ'
    have v₃ := vs' (χ + χ') y J J' hJ hJ'
    rw [map_add e, cPoint_add, hu, map_mul] at v₃
    apply Additive.ofMul.injective
    have a₁ := congrArg Additive.ofMul e₁
    have b₁ := congrArg Additive.ofMul v₁
    have b₂ := congrArg Additive.ofMul v₂
    have b₃ := congrArg Additive.ofMul v₃
    simp only [ofMul_mul, ofMul_inv] at a₁ b₁ b₂ b₃ ⊢
    linear_combination (norm := abel) a₁ + b₁ + b₂ - b₃
end GlobalTheory.ArcSpecialise
