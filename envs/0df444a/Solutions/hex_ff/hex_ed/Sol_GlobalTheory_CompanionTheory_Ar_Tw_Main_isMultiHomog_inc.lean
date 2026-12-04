-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.Main.isMultiHomog_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:32.765295+00:00
-- url     : https://prove2.me/submissions/60af15c6-aa02-4843-9e04-ec69ec3f6d6e

import Mathlib
import Definitions.hex_f2.hex_46.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelongInv_3a954af13e624f25
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatement
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZeroStatement
import Definitions.hex_16.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsPrimeStatement
import Definitions.hex_44.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RingKrullDimTwistSuccStatement
import Definitions.hex_47.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdealStatement
import Definitions.hex_22.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultAtTwistQuadEqStatement
import Definitions.hex_5a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HorizontalDivSuppTwistStatement
import Definitions.hex_b2.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlueStatement
import Definitions.hex_7d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEqStatement
import Definitions.hex_d1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FibreTwistEqUnionEmbeddingsStatement
import Definitions.hex_b6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecompositionStatement
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoincareLelongOfInv
import Theorems.hex_68.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Main_oldIdx_injective
import Theorems.hex_cb.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Tw_oldIdx_injective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Main
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
namespace GlobalTheory.CompanionTheory.Ar.Tw.Main
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {s : MRing ι} {a : K → ℕ} (hs : IsMultiHomog s a) :
    IsMultiHomog (inc s) (fun o => match o with | none => 0 | some k => a k) := by
  classical
  intro m hm o
  simp only [inc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hm
  rw [MvPolynomial.support_rename_of_injective oldIdx_injective] at hm
  obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.mp hm
  cases o with
  | none =>
    show ∑ i, (Finsupp.mapDomain oldIdx m0) ⟨none, i⟩ = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨q, hq⟩
    cases hq
  | some k =>
    show ∑ i, (Finsupp.mapDomain oldIdx m0) ⟨some k, i⟩ = a k
    rw [← hs m0 hm0 k]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finsupp.mapDomain_apply (f := oldIdx (ι := ι)) oldIdx_injective m0 ⟨k, i⟩
end GlobalTheory.CompanionTheory.Ar.Tw.Main
