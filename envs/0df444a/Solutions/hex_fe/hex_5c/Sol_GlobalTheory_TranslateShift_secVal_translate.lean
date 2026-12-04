-- Prove2me | solution 1 for GlobalTheory.TranslateShift.secVal_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:13.024883+00:00
-- url     : https://prove2.me/submissions/88e3eb15-513d-48d1-98ce-540b0cc8b998

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Theorems.hex_cb.hex_b4.Thm_GlobalTheory_TranslateShift_pt_pr
import Theorems.hex_46.hex_59.Thm_GlobalTheory_TranslateShift_pt_tr
import Theorems.hex_88.hex_38.Thm_GlobalTheory_TranslateShift_isLift_famF
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_TranslateShift_isLift_phi
import Theorems.hex_1c.hex_0c.Thm_GlobalTheory_TranslateShift_genVal_phi
import Theorems.hex_f9.hex_39.Thm_GlobalTheory_TranslateShift_genVal_phi_zero
import Theorems.hex_30.hex_74.Thm_GlobalTheory_TranslateShift_secVal_congr
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ConstFam_sval_resF
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TranslateShift
open CubeValues SymmetricSemicharacter EigenNorm FrameValue TwistedTheta ConstFam Out DVR
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable (D : DegPre ℂ)
variable {D} {g : ℕ} {u : HolUnif D.P.A D.P.L g}
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.TranslateShift
theorem _root_.solution (hG : GlobalFnsSt) (h : u.IsAH Hm χ) {k : ℕ} {q : QkPt D ℂ k} {bt : Fin g → ℂ}
    (hb : (show Sp ℂ ⟶ _ from q.g.b.left) = (u.ex bt).left)
    {v : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ q.g.b) (DegPre.lineε k))} (hv : v.IsGen)
    {α α' : D.X} (hα : α + q.y = α') {c c' : Fin g → ℂ} (hc : u.ex c = D.c α) (hc' : u.ex c' = D.c α') {l : Fin g → ℂ}
    (hl : k • bt + c = c' + l) {s : D.SecB k α} {t : D.SecB k (α + q.y)} {t' : D.SecB k α'}
    (hst : ThetaTranslate.IsPhiTranslate D ℂ k q v α s t) (ht : HEq t t') (z : Fin g → ℂ) :
    secVal u D.P.isLB t' (u.ex z).left ![z, z + c', c', 0] =
      secVal u D.P.isLB s (u.ex (z + bt)).left ![z + bt, z + bt + c, c, 0] *
        (Complex.exp (-(Real.pi * hermForm Hm z l)) *
          (genVal u D.P.isLB (q.g.s α) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![c + bt, c, bt, 0] *
            genVal u D.P.isLB v (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![0, bt])) := by
  subst hα
  obtain rfl := eq_of_heq ht
  obtain ⟨⟨w, hw, hw₀⟩, -⟩ := gen_phi hG q v hv α
  rw [← genVal_phi_zero hb hc hc' hw₀, ← genVal_phi h hb hc hc' hl w hw]
  have hJ := good_chartAt (L := D.P.L) D.P.isLB
  have e := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ w).1 (hst w hw hw₀) _ ((u.ex z).left ≫ (sect D).left) pt _ hJ
  rw [sval_resF D ℂ s _ hJ, pt_tr hb] at e
  have e₁ := secVal_eq_mul D.P.isLB e (isLift_famF hc' (pt_pr _)) (isLift_fam hc (z + bt)) (isLift_phi hb hc hc' z)
    fun f => by
      refine Eq.symm ((congrArg (_ * ·) (Fintype.prod_sum_type _)).trans ?_)
      simp only [DegPre.deltaε, phiLift, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      exact (mul_left_comm _ _ _).trans (by rw [mul_inv_cancel, _root_.mul_one])
  refine Eq.trans ?_ e₁
  refine secVal_congr D.P.isLB ?_ (isLift_fam hc' z) (isLift_famF hc' (pt_pr _))
  rw [sval_resF D ℂ t _ hJ, pt_pr]
end GlobalTheory.TranslateShift
