-- Prove2me | solution 1 for GlobalTheory.ArcModel.tauVal_bal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:28.029965+00:00
-- url     : https://prove2.me/submissions/5883750a-7570-419d-8ff8-6b8f2f940417

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_33.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharactersStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ArcModel_jFK_comp_point
import Theorems.hex_1b.hex_6e.Thm_GlobalTheory_ArcModel_genVal_tau
import Theorems.hex_fd.hex_b4.Thm_GlobalTheory_ArcModel_isLift_tau
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
import Theorems.hex_df.hex_de.Thm_GlobalTheory_FrameValue_genVal_rosati
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_FrameValue_isLift_rosati
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcModel
open FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable (D : Out.DegPre ℂ) {g : ℕ} (u : HolUnif D.P.A D.P.L g) (ct : D.X →+ (Fin g → ℂ))
variable {D u ct}
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.ArcModel
theorem _root_.solution (hG : Out.GlobalFnsSt) (h : u.IsAH Hm χ) (hr : u.IsRig D.rig) (hc : ∀ x, u.ex (ct x) = D.c x)
    {f f' : D.P.A ⟶ D.P.A} [IsMonHom f] [IsMonHom f'] (hR : Out.RosatiAdj D.P.A D.P.L f f')
    {F G : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)} (hF : ∀ z, u.ex (F z) = u.ex z ≫ f) (hF' : ∀ z, u.ex (G z) = u.ex z ≫ f')
    {a a' : D.X → D.X} (ha : ∀ x, ct (a x) = F (ct x)) (ha' : ∀ x, ct (a' x) = G (ct x)) (hb : D.TauBal f f' a a') :
    (∀ x z, hermForm Hm (F x) z = hermForm Hm x (G z)) ∧
      ∀ y y', tauVal D u ct (a y) y' = tauVal D u ct y (a' y') := by
  obtain ⟨r, hr₁, hr₀⟩ := exists_ros hG D.P.isAb D.P.isLB f f' hR
  obtain ⟨adj, s⟩ := genVal_rosati D.P.isLB h hF hF' r hr₁ hr₀
  refine ⟨adj, fun y y' => ?_⟩
  have hp : Out.jFK (R := ℂ) ℂ ≫ D.pt2 y y' = (lift (u.ex (ct y)) (u.ex (ct y'))).left := by
    rw [← jFK_comp_point]
    simp only [comp_lift, Out.DegPre.pt2, ← hc]
  have e := genVal_corr (u := u) D.P.isLB (hb r hr₁ hr₀ y y') (y := Out.jFK (R := ℂ) ℂ)
    (z := Sum.elim (tauLift D ct (a y) y') (rosatiLift F G (ct y) (ct y')))
    (z' := tauLift D ct y (a' y'))
    (by
      rintro (k | k)
      · exact isLift_tau hc _ _ k
      · change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, hp]
        exact isLift_rosati hF hF' _ _ k)
    (isLift_tau hc _ _)
    (fun f => by
      simp [Fintype.prod_sum_type, tauLift, rosatiLift, Out.rosatiε, Fin.prod_univ_six, ha, ha']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
  rw [genVal_mul, genVal_pull, hp] at e
  rw [← genVal_tau hr, ← genVal_tau hr]
  exact (_root_.mul_one _).symm.trans ((congrArg _ (s _ _).symm).trans e)
end GlobalTheory.ArcModel
