-- Prove2me | solution 1 for GlobalTheory.ConstPoint.exists_gtPt_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:48.734153+00:00
-- url     : https://prove2.me/submissions/438b4fd5-943e-42f9-8fd5-03a84219e693

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_60.hex_36.Thm_GlobalTheory_ConstPoint_th_pushPt
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_FormalPoint_val_s_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
namespace GlobalTheory.ConstPoint
theorem _root_.solution (hG : GlobalFnsSt) (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ)
    {w : LB.Iso D'.P.L (D.P.L.pull Φ)} (hw : w.IsGen) (e : D'.X →+ D.X)
    (hc : ∀ y, (D'.c y).left ≫ Φ = spMap f ≫ (D.c (e y)).left) {T : Over (Sp R)} {T' : Over (Sp R')}
    (h : T'.left ⟶ T.left) (hh : h ≫ T.hom = T'.hom ≫ spMap f) (g₀ : GtPt D T) :
    ∃ g : GtPt D' T', ∀ y, (∀ k, DegPre.gtφT D' T' g.b y k ≫ Φ = h ≫ DegPre.gtφT D T g₀.b (e y) k) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T'.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
        val (g₀.s (e y)) (r ≫ h) z J =
          (∏ k, ConstFam.wVal w z J J' (r ≫ DegPre.gtφT D' T' g.b y k) ^ DegPre.gtε k) * val (g.s y) r z J' := by
  let ρ : Over.mk (T'.hom ≫ spMap f) ⟶ T := Over.homMk h hh
  have sq : (h ≫ g₀.b.left) ≫ D.P.A.hom = T'.hom ≫ spMap f := by rw [Category.assoc, Over.w, hh]
  let b : T' ⟶ D'.P.A := Over.homMk (gp.1.lift (h ≫ g₀.b.left) T'.hom sq) (gp.1.lift_snd _ _ _)
  have hb : pushPt gp.1.w b = ρ ≫ g₀.b := Over.OverMorphism.ext (gp.1.lift_fst _ _ _)
  have hcP : ∀ y, pushPt gp.1.w (cP D' T' y) = cP D _ (e y) := fun y => Over.OverMorphism.ext (by
    show (T'.hom ≫ (D'.c y).left) ≫ Φ = (T'.hom ≫ spMap f) ≫ (D.c (e y)).left
    rw [Category.assoc, hc, Category.assoc])
  have hψ : ∀ y k, DegPre.gtφT D' T' b y k ≫ Φ = h ≫ DegPre.gtφT D T g₀.b (e y) k := fun y k => by
    fin_cases k
    · refine congrArg (fun q => q.left) ((map_mul (pushHom gp T') (cP D' T' y) b).trans
        (Eq.trans ?_ (MonObj.comp_mul ρ (cP D T (e y)) g₀.b).symm))
      rw [comp_cP, ← hb, ← hcP]; rfl
    · exact congrArg (fun q => q.left) ((hcP y).trans (comp_cP D ρ (e y)).symm)
    · exact congrArg (fun q => q.left) hb
    · exact congrArg (fun q => q.left) ((map_one (pushHom gp T')).trans (MonObj.comp_one ρ).symm)
  choose t ht vt using fun y =>
    ConstFam.exists_gen_through hw D.P.isLB D'.P.isLB (hψ y) (g₀.s (e y)) (g₀.isGen (e y))
  have vt' : ∀ y (z : T'.left) J J', Good D.P.L z J → Good D'.P.L z J' → val (g₀.s (e y)) h z J =
      (ConstFam.wVal w z J J' (cP D' T' y * b).left)⁻¹ * ConstFam.wVal w z J J' (cP D' T' y).left *
        ConstFam.wVal w z J J' b.left * (ConstFam.wVal w z J J' (1 : T' ⟶ D'.P.A).left)⁻¹ *
        val (t y) (𝟙 _) z J' := fun y z J J' hJ hJ' => by
    have v := vt y _ (𝟙 _) z J J' hJ hJ'
    have p := FormalPoint.prod_gtφT (𝟙 T') b y (ConstFam.wVal w z J J')
    rw [Category.id_comp] at v p
    exact v.trans (congrArg (· * _) p)
  refine ⟨⟨b, t, ht, corr_of_val D'.P.isLB fun z J' hJ' => ?_, fun y y' => corr_of_val D'.P.isLB fun z J' hJ' => ?_⟩,
    fun y => ⟨hψ y, vt y⟩⟩
  · obtain ⟨J, hJ⟩ := ConstFam.exists_good' D.P.isLB z
    have v := vt' 0 z J J' hJ hJ'
    rw [map_zero, (val_corr hJ g₀.s_zero h).trans (val_one _), cPoint_zero, _root_.one_mul] at v
    rw [val_one]
    apply Additive.ofMul.injective
    have e' := congrArg Additive.ofMul v
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at e' ⊢
    linear_combination (norm := abel) -e'
  · obtain ⟨J, hJ⟩ := ConstFam.exists_good' D.P.isLB z
    have e₁ := FormalPoint.val_s_add g₀ ρ (z := z) hJ (e y) (e y')
    rw [← hb, ← hcP, ← hcP, th_pushPt hG gp ((isGen_iff w).1 hw) hJ hJ', ← map_add] at e₁
    have v₁ := vt' y z J J' hJ hJ'
    have v₂ := vt' y' z J J' hJ hJ'
    have v₃ := vt' (y + y') z J J' hJ hJ'
    rw [cPoint_add] at v₃
    have c := val_cub D'.cub (𝟙 T') hJ' (cP D' T' y) (cP D' T' y') b
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at c
    refine (val_mul hJ' _ _ _).trans (Eq.trans (congrArg₂ (· * ·) rfl c) (Eq.trans ?_ (val_mul hJ' _ _ _).symm))
    change val (g₀.s (e (y + y'))) h z J * _ = val (g₀.s (e y)) h z J * val (g₀.s (e y')) h z J at e₁
    rw [v₁, v₂, v₃] at e₁
    apply Additive.ofMul.injective
    have a₁ := congrArg Additive.ofMul e₁
    simp only [ofMul_mul, ofMul_inv] at a₁ ⊢
    linear_combination (norm := abel) a₁
end GlobalTheory.ConstPoint
