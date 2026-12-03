-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SecDegreeGe_proof_dfaf075fb4fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:21.131405+00:00
-- url     : https://prove2.me/submissions/a1c22bf0-9b5f-4b7c-b61f-047f6fc47f6f

import Mathlib
import Definitions.hex_62.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSecDegreeGe
import Definitions.hex_b8.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSecFiniteUnit
import Definitions.hex_9a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSecRankSpecialize
import Definitions.hex_40.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Assembly
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_ac.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChowFormHomog
import Definitions.hex_c7.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSecDegreeGe
import Theorems.hex_09.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_SecDegreeGe_map_eval_specRest_c1db2bdd1d7e
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_3b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_IsWeightedHomogeneous_map__27b43c6efe6a
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_d1.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_proof_21ce6d6c2573
import Theorems.hex_09.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_full_8a979d6af9b6
import Theorems.hex_ef.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_proof_12869b5671bd
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_78.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_proof_5ea1ab7636cd
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_full_92368ebdf5f7
import Theorems.hex_80.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormFormGeneric_proof_fa4fec175ea3
import Theorems.hex_69.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormForm_proof_f6470eb724c4
import Theorems.hex_b3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDegree_proof_68e50720dc8e
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_proof_c26640242149
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_26.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_proof_831a604c3c86
import Theorems.hex_53.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_full_591c58d6b949
import Theorems.hex_82.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_proof_453f030cdeef
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_cc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_proof_f184af0dda16
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_ba.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_proof_408f77c658d7
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_32.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_proof_03cffe778f86
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_02.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_proof_116ce7704fa7
import Theorems.hex_ca.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FreeParAlgIndep_full_92bf8fa880c6
import Theorems.hex_ea.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FreeParAlgIndep_proof_97552018069d
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_5d.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_proof_7cec4fb464b7
import Theorems.hex_9c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussEq_proof_40345398bcfa
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_f4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_proof_c7ec941a8f81
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_f8.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_proof_c1a222b85f9e
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_e9.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_proof_655d92c77234
import Theorems.hex_0a.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_full_42640f2d1767
import Theorems.hex_23.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_proof_6e94edb29636
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_c3.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_proof_17e85410d2f3
import Theorems.hex_cd.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_full_f082507b04ee
import Theorems.hex_ca.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_proof_0f7a8f347bb0
import Theorems.hex_1e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_full_c0388e22a0dc
import Theorems.hex_21.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_proof_16442ed8c79d
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_full_8c462bc5a676
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
import Theorems.hex_0d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Vertical_Main_proof_672bfefe9f51
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_full_799e373b4e84
import Theorems.hex_92.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_proof_fe9f2267a875
import Theorems.hex_e2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_full_81cff2ee7885
import Theorems.hex_1b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_proof_90bb5aef2d2d
import Theorems.hex_b8.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_full_5caaa0159231
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_proof_dc3d921e3e2c
import Theorems.hex_72.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_full_1e813d5473c2
import Theorems.hex_4e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_proof_32fc6cd719d5
import Theorems.hex_be.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormIdentity_proof_a9df3967635c
import Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_full_787411ed14ea
import Theorems.hex_83.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_proof_f28ebae2fbe8
import Theorems.hex_5f.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_OrdEq_proof_dc4e6a51d451
import Theorems.hex_35.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_full_2806eb7d8526
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_proof_e1c5efead5be
import Theorems.hex_f8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_full_cba5bd2e1390
import Theorems.hex_0e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_proof_89ccb0a7b1eb
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_full_98a638335fb7
import Theorems.hex_9a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_proof_ca1b5eb77810
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_full_2b8f4f38918e
import Theorems.hex_ce.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_proof_a7a57f4f44d3
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_full_f1284a905258
import Theorems.hex_4f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_proof_387162804e13
import Theorems.hex_b2.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_full_bf95dcbe41bb
import Theorems.hex_73.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_proof_508eb810a7fa
import Theorems.hex_f0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_full_f3233ff86989
import Theorems.hex_34.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_proof_8385afe2af7e
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_full_4fee2338bcc2
import Theorems.hex_7b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_proof_730301ea002c
import Theorems.hex_f2.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_full_935894b0c4a4
import Theorems.hex_a3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_proof_274e432fb2b0
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_full_a62b2d10049c
import Theorems.hex_c8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_proof_7dd2ab686244
import Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_full_5970e19a3861
import Theorems.hex_d4.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_proof_871bb7272d80
import Theorems.hex_fe.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBLinInj_proof_7e8f3cf8cc60
import Theorems.hex_aa.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_full_e6d4f7fde531
import Theorems.hex_ed.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_proof_5499ef21601c
import Theorems.hex_9d.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_full_a1cfa439293b
import Theorems.hex_c1.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_proof_7b1f67fe69a9
import Theorems.hex_08.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecLinNZD_proof_78ad207adbde
import Theorems.hex_fc.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecPointSeparable_full_5619a57be427
import Theorems.hex_d5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecPointSeparable_proof_6e496c6bd361
import Theorems.hex_c1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_full_f332b6da53ed
import Theorems.hex_1b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_proof_b8b519fe2ec3
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_d0.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_proof_172508824a98
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_43.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_proof_780325c50d42
import Theorems.hex_28.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_full_e221885a413a
import Theorems.hex_3e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_proof_5a3f61a13b5b
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_fb.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_proof_cbb06f69eb13
import Theorems.hex_da.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecResidue_proof_62605cd37d88
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_67.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_proof_5605baf82bc9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674
import Theorems.hex_ba.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_proof_84fc7ba4561c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open SecDegreeGe
namespace GroundTheory.Heights₂.Heights
namespace SecDegreeGe
theorem _root_.solution (hFin : SecFiniteUnit.Statement) (hSpec : SecRankSpecialize.Statement) :
    SecDegreeGe.Statement := by
  intro k E _ _ _ _ n e δ Q g y hQ hg hδ hne
  refine ⟨hFin k E n e δ Q g y hg hδ (isUnit_iff_ne_zero.2 hne), ?_⟩

  let 𝔭 : Ideal (MvPolynomial (Vertical.Par e n) E) := RingHom.ker (eval y)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime 𝔭
  have : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  let K := FractionRing (MvPolynomial (Vertical.Par e n) E)
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Vertical.Par e n) E) R,
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Vertical.Par e n) E) R K,
      ← IsScalarTower.algebraMap_apply k (MvPolynomial (Vertical.Par e n) E) K]
  let π : R →+* E := IsLocalization.lift (M := 𝔭.primeCompl) (g := eval y)
    (fun s => isUnit_iff_ne_zero.2 fun h => s.2 (RingHom.mem_ker.2 h))
  have hπ : ∀ p, π (algebraMap (MvPolynomial (Vertical.Par e n) E) R p) = eval y p := fun p => IsLocalization.lift_eq _ _
  let _ : Algebra R E := π.toAlgebra
  let Y : Vertical.Par e n → R := fun p => algebraMap (MvPolynomial (Vertical.Par e n) E) R (X p)
  have hπY : algebraMap R E ∘ Y = y := funext fun p => by
    simp [RingHom.algebraMap_toAlgebra, Y, hπ]
  have hπk : (algebraMap R E).comp (algebraMap k R) = algebraMap k E := by
    ext a
    show π (algebraMap k R a) = algebraMap k E a
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Vertical.Par e n) E) R, hπ,
      MvPolynomial.algebraMap_apply, eval_C]
  have hsurj : Function.Surjective (algebraMap R E) := fun a =>
    ⟨algebraMap (MvPolynomial (Vertical.Par e n) E) R (C a), by simp [RingHom.algebraMap_toAlgebra, hπ]⟩

  have hunit : IsUnit (eval (fun j => Y (.inr j)) (Vertical.specRest (algebraMap k R) g Y)) := by
    have h1 := map_eval_specRest (algebraMap k R) (algebraMap R E) g Y
    rw [hπk, hπY] at h1
    have hker : RingHom.ker (algebraMap R E) = IsLocalRing.maximalIdeal R := by
      haveI := RingHom.ker_isMaximal_of_surjective _ hsurj
      exact IsLocalRing.eq_maximalIdeal this
    by_contra hu
    have hm : eval (fun j => Y (.inr j)) (Vertical.specRest (algebraMap k R) g Y) ∈
        RingHom.ker (algebraMap R E) := by
      rw [hker]; exact (IsLocalRing.mem_maximalIdeal _).2 hu
    have hv : (fun j => algebraMap R E (Y (.inr j))) = fun j => y (.inr j) :=
      funext fun j => congrFun hπY (.inr j)
    rw [RingHom.mem_ker, h1, hv] at hm
    exact hne hm
  have hB := hFin k R n e δ Q g Y hg hδ hunit
  have hle := hSpec R K E n e (Q.map (MvPolynomial.map (algebraMap k R))) Y hsurj hB
  have hmapK : (Q.map (MvPolynomial.map (algebraMap k R))).map (MvPolynomial.map (algebraMap R K)) =
      Q.map (MvPolynomial.map (algebraMap k K)) := by
    rw [Ideal.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_) <;>
      simp [← IsScalarTower.algebraMap_apply]
  have hmapE : (Q.map (MvPolynomial.map (algebraMap k R))).map (MvPolynomial.map (algebraMap R E)) =
      Q.map (MvPolynomial.map (algebraMap k E)) := by
    rw [Ideal.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, map_C]
      exact congrArg C (RingHom.congr_fun hπk a)
    · simp
  rw [hmapK, hmapE, hπY] at hle

  have hind : AlgebraicIndependent k (algebraMap R K ∘ Y) := by
    have h0 : AlgebraicIndependent k (X : Vertical.Par e n → MvPolynomial (Vertical.Par e n) E) :=
      (MvPolynomial.algebraicIndependent_X _ _).restrictScalars
        (FaithfulSMul.algebraMap_injective k E)
    let f : MvPolynomial (Vertical.Par e n) E →ₐ[k] K :=
      (IsScalarTower.toAlgHom k R K).comp
        (IsScalarTower.toAlgHom k (MvPolynomial (Vertical.Par e n) E) R)
    have hinj : Function.Injective f :=
      (IsFractionRing.injective R K).comp
        (IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors 𝔭))
    have h1 : AlgebraicIndependent k (f ∘ X) := h0.map' hinj
    have heq : f ∘ X = algebraMap R K ∘ Y := funext fun p => rfl
    rwa [heq] at h1
  have hgen := Vertical.ChowSecDegree.proof
    (Vertical.ChowNormForm.proof
      (Vertical.ChowNormFormGeneric.proof Vertical.SecAlgFinite.full Vertical.GenSecDomain.full
        Vertical.GenSecSeparable.full Vertical.ChowSecDvd.full Vertical.NormFormIrreducible.full
        Vertical.GenChowIrreducible.full Vertical.NormFormDvd.full)
      Vertical.SecAlgFieldChange.full)
    Vertical.ChowFormHomog.full Vertical.NormFormEval.full k K n e Q g (algebraMap R K ∘ Y) hind hQ hg
  have hdeg : δ = chowDegree Q (e + 1) :=
    Vertical.chowForm_degree_unique (Nat.succ_pos e) hg hg hδ
      (Vertical.ChowFormHomog.full k n (e + 1) Q g hg)
  rw [hgen] at hle
  exact hdeg ▸ hle
end SecDegreeGe
end GroundTheory.Heights₂.Heights
