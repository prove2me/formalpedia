-- Prove2me | solution 1 for GlobalTheory.CovPull.frBor_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:56:17.139125+00:00
-- url     : https://prove2.me/submissions/30e3061b-ebc4-490f-b43a-8179cd91b178

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValueBelow
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_62.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTopBaseModel
import Definitions.hex_c9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HolomorphicCuspFormsFramesLeSpanShortThetaReadin
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeClauses
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullbackSectionToLevelCover
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_95.hex_33.Thm_GlobalTheory_AnValGenCorr_exists_chart
import Theorems.hex_8f.hex_c0.Thm_GlobalTheory_AnValGenRd_exists_chart
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_Dict_Lift_exists_chart
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_76.hex_06.Thm_GlobalTheory_FrameLift_exists_pm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_FrameLift_exists_pm_iso
import Theorems.hex_97.hex_59.Thm_GlobalTheory_FrameLift_frOver_iff
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_FrameLift_pm_cond
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_FrameLift_pm_ext
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_59.hex_df.Thm_GlobalTheory_FrameLift_pull_scal_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_Frames_SecCalc_pm_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_PowBasis_comb_iff
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_60.hex_1e.Thm_GlobalTheory_Reg_ReframeEx_comb_iff
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_TransferCompare_comb_iff
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_TwistBC_Tr_comb_iff
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameLift
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CovPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
namespace GlobalTheory.CovPull
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] [Algebra d.c₂.F S] {t : Ix Dw → Sˣ}
    {y y' : FrPt Xo c S} {y₂ y₂' : FrPt d.Xo₂ d.c₂ S} (h : FrOver d y₂ y) (h' : FrOver d y₂' y')
    (hb : FrBor t y₂ y₂') : FrBor t y y' := by
  obtain ⟨e, hu, w, p, hw, p₁, p₂, H⟩ := (frOver_iff d _ _).1 h
  obtain ⟨e', hu', w', p', hw', p₁', p₂', H'⟩ := (frOver_iff d _ _).1 h'
  obtain rfl : w = w' := rigidified_iso_unique GlobalTheory.abelianSchemeLaws_all.1.globalFns (UnivPol.pol d.Xo₂)
    Xo.univ.t.PP.isLB d.m.φ w w' hw.1 hw'.1 _ _ hw.2 hw'.2
  obtain ⟨ex, bu, b, b₁, b₂, hbs⟩ := hb
  have ex' : y'.x = y.x := by rw [← e', ← e, ex]
  obtain ⟨a, a₁, a₂⟩ := exists_pm (G := Xo.univ.t.G) (x := y.x) (fst (Over.mk y'.x) Xo.univ.t.G).left
    (snd (Over.mk y'.x) Xo.univ.t.G).left (by rw [← ex']; exact pm_cond _)
  obtain ⟨q, k, q₁, q₂, hk, -⟩ := exists_pm_iso d.m e'
  obtain rfl : p' = q := pm_ext (p₁'.trans q₁.symm) (p₂'.trans q₂.symm)
  have sq : p' ≫ a = b ≫ p := by
    refine pm_ext ?_ ?_
    · rw [Category.assoc, a₁, p₁', Category.assoc, p₁, ← Category.assoc, b₁]
    · rw [Category.assoc, a₂, p₂', Category.assoc, p₂, b₂]
  refine ⟨ex', fun τ i => ?_, a, a₁, a₂, ?_⟩
  · obtain ⟨cf, c₁, c₂, hcf⟩ := bu τ i
    refine ⟨cf, c₁, c₂, ?_⟩
    have := (comb_iff d.m e (fun j => (y₂.tan τ j).1) cf (ex ▸ (y₂'.tan τ i).1)).1 hcf
    rw [funext (hu τ), hu'] at this
    exact this
  · refine (pull_scal_iff a₁ (fst (Over.mk y.x) Xo.univ.t.G).left (toΓ S (t none)) y.s y'.s).2
      fun Z r z i hi => ?_
    have er : (r ≫ k) ≫ p' = r := by rw [Category.assoc, hk, Category.comp_id]
    obtain ⟨j, hj⟩ := exists_chart d.Xo₂.univ.t.PP.isLB ((snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left ((r ≫ k) z))
    have hi₀ : (snd (Over.mk y'.x) Xo.univ.t.G).left (((r ≫ k) ≫ p') z) ∈ Xo.univ.t.PP.L.U i :=
      (congrArg (fun x => (snd (Over.mk y'.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U i) (pt_eq er z)).mpr hi
    have hi' : d.m.φ ((snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left ((r ≫ k) z)) ∈ Xo.univ.t.PP.L.U i :=
      (congrArg (· ∈ Xo.univ.t.PP.L.U i) (pt_eq p₁' ((r ≫ k) z))).mp hi₀
    have k₂ := H' Z (r ≫ k) z i j hi' hj
    have k₁ := (pull_scal_iff b₁ (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left (toΓ S (t none)) y₂.s y₂'.s).1 hbs
      Z (r ≫ k) z j hj
    have k₃ := H Z ((r ≫ k) ≫ b) z i j
      ((congrArg (fun t => d.m.φ t ∈ Xo.univ.t.PP.L.U i) (pt_eq b₁ ((r ≫ k) z))).mpr hi')
      ((congrArg (· ∈ d.Xo₂.univ.t.PP.L.U j) (pt_eq b₁ ((r ≫ k) z))).mpr hj)
    have e2 : r ≫ a = ((r ≫ k) ≫ b) ≫ p := by
      calc r ≫ a = ((r ≫ k) ≫ p') ≫ a := by rw [er]
        _ = (r ≫ k) ≫ (p' ≫ a) := Category.assoc _ _ _
        _ = (r ≫ k) ≫ (b ≫ p) := by rw [sq]
        _ = ((r ≫ k) ≫ b) ≫ p := (Category.assoc _ _ _).symm
    have e3 : (r ≫ a) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left =
        ((r ≫ k) ≫ b) ≫ (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left := by
      calc (r ≫ a) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = r ≫ (fst (Over.mk y'.x) Xo.univ.t.G).left := by
            rw [Category.assoc, a₂]
        _ = ((r ≫ k) ≫ p') ≫ (fst (Over.mk y'.x) Xo.univ.t.G).left := by rw [er]
        _ = (r ≫ k) ≫ (fst (Over.mk y₂'.x) d.Xo₂.univ.t.G).left := by rw [Category.assoc, p₂']
        _ = ((r ≫ k) ≫ b) ≫ (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left := by rw [Category.assoc (r ≫ k) b, b₂]
    have e4 : ((r ≫ k) ≫ b) ≫ (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left =
        (r ≫ k) ≫ (snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left := by rw [Category.assoc, b₁]
    rw [e3, e2, k₃, e4]
    conv_lhs => rw [← er]
    rw [k₂, k₁, mul_left_comm]
end GlobalTheory.CovPull
