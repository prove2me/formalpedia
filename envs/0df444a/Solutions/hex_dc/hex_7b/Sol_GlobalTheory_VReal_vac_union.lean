-- Prove2me | solution 1 for GlobalTheory.VReal.vac_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:41.854488+00:00
-- url     : https://prove2.me/submissions/20c7fbcb-55d1-4421-a413-f41eb9bb8576

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmooth
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctions
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContraction
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_ff.hex_24.Thm_GlobalTheory_DisjComb_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_HeisComb_main
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VReal
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.VReal
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (P : Pl D → Prop) (LS : Lat S) (LT : Lat T) (f : WO S T → ℂ)
    (hS : IsSelfDualC S LS) (hT : IsSelfDualC T LT) (h1 : Vac ψ S T LS LT P f) (h2 : Vac ψ S T LS LT (fun p => ¬ P p) f) :
    Vac ψ S T LS LT (fun _ => True) f := by
  have H := (GlobalTheory.DisjComb.main D ψ hψ S T P (fun p => ¬ P p) (fun p hp hq => hq hp)).2.2.2.2 LS LT f hS hT
  have e : (fun p => P p ∨ ¬ P p) = fun _ => True := funext fun p => propext ⟨fun _ => trivial, fun _ => em _⟩
  have h3 := H.2 ⟨h1, h2⟩
  rwa [e] at h3
end GlobalTheory.VReal
