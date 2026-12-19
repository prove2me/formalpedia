-- Prove2me | solution 1 for GlobalTheory.CellEvalNM.localTerm_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:01:02.822142+00:00
-- url     : https://prove2.me/submissions/573a565c-8ef4-4adb-924a-1d5de0e7d67f

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProd
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_ef.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMulSupSFinGL
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SuperDiagBlockGL
import Definitions.hex_ed.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerCommuteOfOneOff
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerEqProdLocalDiagonal
import Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdelicAbsDetPowDiagonalUniformizerMul
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_42.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCutOperatorTransferAdelicWhittaker
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Definitions.hex_43.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedIntegrandMeasurableInvariantBounded
import Definitions.hex_1c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergLocalTermEqSphericalWhittakerProduc
import Definitions.hex_79.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsValLastRowEqOne
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CellEvalNM_padNat_self
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_CellEvalNM_sphW_pad
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_37.Thm_GlobalTheory_RapidDecayReal_key
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CellEvalNM
open GlobalTheory.RSnmUnf
namespace GlobalTheory.CellEvalNM
theorem _root_.solution (q : ℕ) (hq : 0 < q) {j n : ℕ} (hj : j ≤ n) (α : Fin n → ℂ) (β : Fin j → ℂ) (x y : ℝ)
    (hy : y = x - ((n : ℝ) - j) / 2) (v : Fin j → ℤ) (h0 : ∀ i, 0 ≤ v i) (hv : Antitone v) :
    (((q : ℝ) ^ GlobalTheory.CellDec.wtS j v : ℝ) : ℂ) *
      (sphW q α (padNat fun i => (v i).toNat) * conj (sphW q β (fun i => (v i).toNat))) *
      (((q : ℝ) ^ (-y * ∑ i, (v i : ℝ)) : ℝ) : ℂ) = rsTermNM q α β x v := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ := sphW_pad q hq le_rfl β v h0 hv
  rw [padNat_self] at hβ
  have key2 : (((q : ℝ) ^ (-x * ∑ i, (v i : ℝ)) : ℝ) : ℂ) = ((q : ℂ) ^ (-(x : ℂ))) ^ (∑ i, (v i).toNat) := by
    have e : (q : ℂ) ^ (-(x : ℂ)) = (((q : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hqR.le]
      push_cast
      rfl
    rw [e, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqR.le]
    congr 3
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    exact_mod_cast (Int.toNat_of_nonneg (h0 i)).symm
  rw [sphW_pad q hq hj α v h0 hv, hβ, rsTermNM, if_pos ⟨h0, hv⟩, ← key2, map_mul, Complex.conj_ofReal]
  set s : ℝ := ∑ i, (v i : ℝ)
  set A : ℝ := (q : ℝ) ^ (-((GlobalTheory.CellDec.wtS j v : ℝ) + ((n : ℝ) - j) * s) / 2) with hA
  set A' : ℝ := (q : ℝ) ^ (-((GlobalTheory.CellDec.wtS j v : ℝ) + ((j : ℝ) - j) * s) / 2) with hA'
  have key : (q : ℝ) ^ GlobalTheory.CellDec.wtS j v * (A * A') * (q : ℝ) ^ (-y * s) = (q : ℝ) ^ (-x * s) := by
    rw [hA, hA', ← Real.rpow_intCast, ← Real.rpow_add hqR, ← Real.rpow_add hqR, ← Real.rpow_add hqR, hy]
    congr 1
    ring
  rw [← key]
  push_cast
  ring
end GlobalTheory.CellEvalNM
