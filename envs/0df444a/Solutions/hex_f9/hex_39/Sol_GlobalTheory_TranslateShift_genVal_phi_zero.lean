-- Prove2me | solution 1 for GlobalTheory.TranslateShift.genVal_phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:09.119089+00:00
-- url     : https://prove2.me/submissions/618faa96-a28e-43dc-8ae7-4b2ba608b11f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
import Theorems.hex_16.hex_14.Thm_GlobalTheory_TranslateShift_pt_zero
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_TranslateShift_isLift_phi
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution {p : GtPtF D ℂ} {bt : Fin g → ℂ}
    (hb : (show Sp ℂ ⟶ _ from p.b.left) = (u.ex bt).left)
    {α y : D.X} {c c' : Fin g → ℂ} (hc : u.ex c = D.c α) (hc' : u.ex c' = D.c (α + y)) {k : ℕ}
    {v : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ p.b) (DegPre.lineε k))}
    {w : LB.Gen (LB.LinComb D.P.L (DegPre.phiφ D ℂ y α p.b) (DegPre.deltaε k))}
    (hw : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ w (DegPre.zF D ℂ).left)
      (LB.mulGen D.P.L _ _ _ _ (p.s α) v)) :
    genVal u D.P.isLB w ((u.ex 0).left ≫ (sect D).left) (phiLift c c' bt 0) =
      genVal u D.P.isLB (p.s α) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![c + bt, c, bt, 0] *
        genVal u D.P.isLB v (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![0, bt] := by
  have hz := isLift_phi hb hc hc' 0
  rw [pt_zero] at hz ⊢
  rw [← genVal_pull]
  have e : basePt ≫ p.b = u.ex bt := Over.OverMorphism.ext ((Category.id_comp _).trans hb)
  have a : ∀ (q : TF (R := ℂ) ℂ ⟶ D.P.A) x, basePt ≫ q = u.ex x →
      (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ≫ q.left = (u.ex x).left := fun q x hq => congrArg (fun m => m.left) hq
  have e₁ : basePt ≫ DegPre.cF D ℂ α = u.ex c := by
    rw [← Category.assoc, Subsingleton.elim (basePt ≫ toUnit _) (𝟙 _), Category.id_comp, hc]
  have e₀ : basePt ≫ DegPre.zeroF D ℂ = u.ex 0 := (MonObj.comp_one _).trans (ex_zero u).symm
  refine (genVal_corr D.P.isLB hw (z' := Sum.elim ![c + bt, c, bt, 0] ![0, bt])
    (fun i => (Category.assoc _ _ _).symm.trans (hz i)) ?_ fun f => ?_).trans (genVal_mul _ _ _ _ _)
  · rintro (i | i) <;> fin_cases i
    · exact a _ (c + bt) ((MonObj.comp_mul _ _ _).trans (by rw [e, e₁, u.ex_add]))
    · exact a _ _ e₁
    · exact a _ _ e
    · exact a _ _ e₀
    · exact a _ _ e₀
    · exact a _ _ e
  · simp only [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_two, DegPre.deltaε, DegPre.famε, phiLift,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, DegPre.gtε, DegPre.lineε, zero_add, add_comm bt c]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow]
    module
end GlobalTheory.TranslateShift
