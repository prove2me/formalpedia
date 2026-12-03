-- Prove2me | solution 1 for PositivityTheory.Xgp.nef_curve.mass_sys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:20:50.077269+00:00
-- url     : https://prove2.me/submissions/32c06830-04b1-406d-88f3-110b1ebf7732

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_72.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XResLift
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_2f.hex_b3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XNefCurve
import Theorems.hex_d0.hex_5d.Thm_PositivityTheory_Xgp_nef_curve_mass_add
import Theorems.hex_5a.hex_6e.Thm_PositivityTheory_Xgp_nef_curve_mass_rsmul
import Theorems.hex_d6.hex_cb.Thm_PositivityTheory_Xgp_nef_curve_mass_nonneg
import Theorems.hex_da.hex_12.Thm_PositivityTheory_Xgp_nef_curve_mass_fun
import Theorems.hex_1f.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_pullPsh
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.nef_curve
open GlobalTheory.CompanionTheory.Ar.PB.FA.BlockPot
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace Y] [T2Space Y] {B : FinHolAtlas 1 Y}
namespace PositivityTheory.Xgp.nef_curve
theorem _root_.solution {D : ℕ} {σ : Type} (S : AnSys D σ) {g : Y → S.X} (hg : HoloMap B S.A g) (a : σ) :
    0 ≤ mass B ((S.th a).pullback g hg.1) ∧
      ((∀ t, IsPsh S.A ((S.potT a t).rsmul (-1))) → mass B ((S.th a).pullback g hg.1) ≤ 0) := by
  obtain ⟨ht0, -, hreg⟩ := S.reg a
  have hth : IsPotential S.A (S.th a) := (S.sing a).1
  have hpb := fun (Q : LocPot S.X) hQ => isPotentialPullback S.A B g hg Q hQ
  have hpp := fun (Q : LocPot S.X) hQ =>
    (GlobalTheory.CompanionTheory.Ar.Giv.pullPsh S.A B g hg Q Set.univ (fun _ => 0) isOpen_univ hQ).2.1
  have hT : ∀ t, 0 < t → t ≤ S.t₀ → IsPotential S.A (S.potT a t) := fun t h1 h2 =>
    isPotentialAdd _ _ _ hth (isPotential_ofFun _ _ (hreg t h1 h2).1)
  have hM : ∀ t, 0 < t → t ≤ S.t₀ → mass B ((S.potT a t).pullback g hg.1) = mass B ((S.th a).pullback g hg.1) := by
    intro t h1 h2
    have hs : B.Smooth (S.phT a t ∘ g) :=
      (GlobalTheory.CompanionTheory.Ar.Giv.pullPsh S.A B g hg _ Set.univ (S.phT a t) isOpen_univ hth).1 (hreg t h1 h2).1
    exact mass_fun (hpb _ hth) hs
  constructor
  · have hlim : Tendsto (fun t : ℝ => mass B ((S.th a).pullback g hg.1) + ReciprocityTheory.AnForm.P.epsT S.C t * mass B (S.Θ.pullback g hg.1))
        (𝓝[>] 0) (𝓝 (mass B ((S.th a).pullback g hg.1) + (S.C * 0) * mass B (S.Θ.pullback g hg.1))) := by
      refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
      have h1 : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
        simp only [one_div]
        exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
      have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [one_mul, add_zero, pow_one] at h2
      refine ((h2.comp h1).const_mul S.C).congr fun t => ?_
      simp only [ReciprocityTheory.AnForm.P.epsT, Function.comp, mul_div_assoc]
    rw [mul_zero, zero_mul, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT ht0] with t ht
    have hP : IsPotential S.A (S.potT a t + S.Θ.rsmul (ReciprocityTheory.AnForm.P.epsT S.C t)) :=
      isPotentialAdd _ _ _ (hT t ht.1 ht.2) (isPotentialRsmul _ _ _ S.potΘ)
    have h0 := mass_nonneg (hpb _ hP) (hpp _ hP (hreg t ht.1 ht.2).2.2.2.2.1)
    have e1 : (S.potT a t + S.Θ.rsmul (ReciprocityTheory.AnForm.P.epsT S.C t)).pullback g hg.1 =
        (S.potT a t).pullback g hg.1 + (S.Θ.pullback g hg.1).rsmul (ReciprocityTheory.AnForm.P.epsT S.C t) := rfl
    rwa [e1, mass_add (hpb _ (hT t ht.1 ht.2)) (isPotentialRsmul _ _ _ (hpb _ S.potΘ)),
      mass_rsmul (hpb _ S.potΘ), hM t ht.1 ht.2] at h0
  · intro hfl
    have hP := isPotentialRsmul _ (-1) _ (hT _ ht0 le_rfl)
    have h0 := mass_nonneg (hpb _ hP) (hpp _ hP (hfl _))
    have e1 : ((S.potT a S.t₀).rsmul (-1)).pullback g hg.1 = ((S.potT a S.t₀).pullback g hg.1).rsmul (-1) := rfl
    rw [e1, mass_rsmul (hpb _ (hT _ ht0 le_rfl)), hM _ ht0 le_rfl] at h0
    linarith
end PositivityTheory.Xgp.nef_curve
