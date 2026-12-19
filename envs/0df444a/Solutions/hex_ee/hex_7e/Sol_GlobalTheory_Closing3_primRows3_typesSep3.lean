-- Prove2me | solution 1 for GlobalTheory.Closing3.primRows3_typesSep3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:04:38.100667+00:00
-- url     : https://prove2.me/submissions/d9d8edae-7918-46b9-821a-9da54fbe1563

import Mathlib
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatticeFramesOfHyps
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Params
import Definitions.hex_6e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimRows3OfParts
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertJunkColIn3
import Definitions.hex_1c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialLFunctionFromPrintResultsStatement
import Definitions.hex_6a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesLiftDataStatement
import Definitions.hex_bd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneGivesUnitEquivStatement
import Definitions.hex_17.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneRationalRowsSizedStatement
import Definitions.hex_ab.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestsModularLatticeOfCoreCompatibilityStatement
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTestPositiveLevelsKappaStatement
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealDataWeightVectorFamilyStatement
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealDataWeightVectorFamilyCore
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_f2.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hH2
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_4b.hex_c0.Thm_GlobalTheory_Hk3_inertJunk_iff
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterMatchingGaps_PartsMatch_char
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_bd.hex_70.Thm_GlobalTheory_T_liftTests_modularLattice_of_coreCompatibility
import Theorems.hex_a9.hex_be.Thm_GlobalTheory_T_lift_test_positive_levels_kappa
import Theorems.hex_26.hex_8d.Thm_GlobalTheory_T_multiplicity_one_gives_lift_data
import Theorems.hex_70.hex_ef.Thm_GlobalTheory_T_multiplicity_one_gives_unit_equiv
import Theorems.hex_42.hex_e2.Thm_GlobalTheory_T_multiplicity_one_rational_rows_sized
import Theorems.hex_af.hex_99.Thm_GlobalTheory_T_partial_L_function_of_hypotheses
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_T_real_data_weight_vector_family
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4c.hex_cd.Thm_GlobalTheory_primRows3_of_parts
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
open GlobalTheory GlobalTheory.Closing3
namespace GlobalTheory.Closing3
theorem _root_.solution : Hypotheses3 → GlobalTheory.Published.RegularisedSiegelWeilFirstTerm → GlobalTheory.Published.HeckeLPartialContinuation → ∀ eps : ℝ, 0 < eps → ∃ x₀ : ℝ, ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat3 D A3 T.Q.c.F) (F : Face3 D A3) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.toRealDat.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R.toRealDat i Unit (fun _ => A3.A.μ0)), ∀ (L : SizeData₂ D), L.sc.eps = eps → x₀ ≤ L.sc.x → Formalism.MainNotions.SizesAt L → Nonempty (ParameterChoice' D L) → TiesB R F → TiesG T R κ v₀ O → GlobalTheory.CuspMult.MultEq R.toRealDat → Formalism.IndefR.Rat.RowTest (R.toCx3 F) → PrimRows3 R F ∧ A3.fam3.TypesSep3 ∧ ∃ tr, R.TrISem F tr ∧ GlobalTheory.Hk3.TrISepWith A3 tr := by
  intro P hRSW hHL eps heps
  obtain ⟨x₀, hx₀⟩ := GlobalTheory.T.multiplicity_one_rational_rows_sized P eps heps
  refine ⟨x₀, ?_⟩
  intro D G _ _ Pl0 I0 T0 A3 T _ R F κ v₀ O L hLe hLx hSz hPar hT hG hM hRT
  obtain ⟨_hGiven, hGS, hCD, hLI, _hTR, _hUI, _hUIW⟩ := GlobalTheory.T.multiplicity_one_gives_lift_data P R F hT hM
  obtain ⟨hOk, hGU, hGE, _hBlk, hA, hB⟩ := GlobalTheory.T.multiplicity_one_gives_unit_equiv P R F hT hM
  obtain ⟨hPos, hK, hH2⟩ := hx₀ R F L hLe hLx hSz hPar hT hM hRT
  obtain ⟨hLT, hLTB, hML⟩ := GlobalTheory.T.liftTests_modularLattice_of_coreCompatibility T R F κ v₀ O hT hG
  have hU : R.toRealDat.LUnif := hG.unif
  obtain ⟨_hLev, _hW, hHk, hTS, htr⟩ := GlobalTheory.T.lift_test_positive_levels_kappa P R F hT hM hU hLT hPos hK
  obtain ⟨hGal, hPP⟩ := GlobalTheory.T.real_data_weight_vector_family P hRSW hHL T R F κ v₀ O hT hG hM hRT hPos hK
  have hJ := (GlobalTheory.Hk3.inertJunk_iff A3).1 hT.junk
  have hOnto := GlobalTheory.T.partial_L_function_of_hypotheses P.q5 P.q4 P.q2 P.q1 P.q7 P.q9 P.q10 P.q11 hRSW hHL R F hT.ok hT.char hT.ex hT.host hT.params
    hT.ccK hT.guard hT.types hOk.2 hGE hU
  have hPrim := GlobalTheory.primRows3_of_parts P.q2 P.q1 R F hLI hT.ok hT.char hT.ex hJ hGS hCD hM hOk.1 hOk.2 hHk hGU hGE hRT hLT hLTB
    hOnto hPos hPP hH2 hB hU hML hA hGal
  exact ⟨hPrim, hTS, htr⟩
end GlobalTheory.Closing3
