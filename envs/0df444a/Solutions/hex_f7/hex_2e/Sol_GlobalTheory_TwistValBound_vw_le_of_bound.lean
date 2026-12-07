-- Prove2me | solution 1 for GlobalTheory.TwistValBound.vw_le_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:01.457434+00:00
-- url     : https://prove2.me/submissions/346c4f46-d227-4874-850e-75c5005e3c97

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
import Theorems.hex_bb.hex_93.Thm_GlobalTheory_TwistValBound_proportional
import Theorems.hex_d5.hex_ce.Thm_GlobalTheory_TwistValBound_ordK_algebraMap
import Theorems.hex_3a.hex_1e.Thm_GlobalTheory_TwistValBound_ordK_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_TwistValBound_ordK_nonneg_of_mem
import Theorems.hex_ea.hex_3c.Thm_GlobalTheory_TwistValBound_vK_eq
import Theorems.hex_41.hex_93.Thm_GlobalTheory_TwistValBound_ordR_pos
import Theorems.hex_81.hex_fb.Thm_GlobalTheory_TwistValBound_vK_map
import Theorems.hex_a2.hex_09.Thm_GlobalTheory_TwistValBound_vK_mul
import Theorems.hex_16.hex_f5.Thm_GlobalTheory_TwistValBound_vK_unit
import Theorems.hex_cb.hex_ef.Thm_GlobalTheory_TwistValBound_vw_eq_vAdd
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_TwistValBound_vw_mul
import Theorems.hex_03.hex_f9.Thm_Formalism_DivisionValues_ReductionFirst_vw_mul
import Theorems.hex_69.hex_b3.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_mul
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b3.hex_6a.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_partC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_2d.hex_84.Thm_Formalism_MainNotions_G_Joints_vK_eq
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_c7.hex_69.Thm_Formalism_MainNotions_TwOe_vK_map
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_FunObj_SqNum_IsMinPol_ne_zero
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1b.hex_37.Thm_GlobalTheory_RowClaim_FormulaAt_ne_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_Square_Sq_Twisted_ne_zero
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_2f.hex_e5.Thm_P2M_Formalism_BasicNotions_Examples__Tame_val_eq_210212283d05
import Theorems.hex_2a.hex_64.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_vw_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound
namespace GlobalTheory.TwistValBound
theorem _root_.solution : ∀ {D : D7} (nch : NChoice D) (w : D.what₂.places.Pl) (N0 : D.ntw.Tw → ℕ) (lam : D.ntw.abelian₂ (nch.twI w)) (a : ℤ)
    (u : (nch.Oe w)ˣ) (z : D.what₂.LL),
    BlochKatoReduction.Gen.partC N0 (nch.twI w) (nch.Q w) (nch.k' w) (nch.psi' w ^ a) (twEps D (nch.twI w)) →
    nch.embW w z * nch.kMapE w (BlochKatoReduction.Gen.kMap D.ntw (nch.twI w) (nch.k' w) (∑ δ, D.ntw.th (nch.twI w) ∅ lam δ)) =
      algebraMap (nch.Oe w) (FractionRing (nch.Oe w)) (u : nch.Oe w) *
        nch.kMapE w (BlochKatoReduction.Gen.thEval D.ntw (nch.twI w) (nch.Q w) lam (nch.k' w)
          (BlochKatoReduction.Gen.psiAt (D.ntw.sideL (nch.twI w) lam) (nch.psi' w ^ a))) →
    (Formalism.DivisionValues.vw (D.plEq w) z : ℝ) ≤ (Formalism.DivisionValues.vw (D.plEq w) ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) : ℝ) / ((D.what₂.places.resChar w : ℕ) : ℝ) ^ 2 := by
  intro D nch w N0 lam a u z hC hid
  obtain ⟨hne, -, hle⟩ := hC lam
  set T := BlochKatoReduction.Gen.thEval D.ntw (nch.twI w) (nch.Q w) lam (nch.k' w)
    (BlochKatoReduction.Gen.psiAt (D.ntw.sideL (nch.twI w) lam) (nch.psi' w ^ a)) with hT
  unfold BlochKatoReduction.Gen.c0 twEps at hle
  set S := ∑ δ, D.ntw.th (nch.twI w) ∅ lam δ with hS
  have hl := nch.twI_l w
  set l := D.what₂.places.resChar w with hldef
  have hlp : l.Prime := D.what₂.places.resChar_prime w
  have hlL : (l : D.what₂.LL) ≠ 0 := Nat.cast_ne_zero.mpr hlp.ne_zero
  have hlE : (l : nch.Oe w) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (nch.Oe w) (FractionRing (nch.Oe w))) h
    rw [map_natCast, map_zero, ← map_natCast (nch.embW w)] at h1
    exact hlL ((map_eq_zero _).1 h1)
  have hlk : (l : D.ntw.Ok (nch.twI w) (nch.k' w)) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (D.ntw.Ok (nch.twI w) (nch.k' w)) (nch.Oe w)) h
    rw [map_natCast, map_zero] at h1
    exact hlE h1
  have hlO : (l : D.ntw.O (nch.twI w)) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap (D.ntw.O (nch.twI w)) (D.ntw.Ok (nch.twI w) (nch.k' w))) h
    rw [map_natCast, map_zero] at h1
    exact hlk h1
  have huO : ¬ IsUnit (l : D.ntw.O (nch.twI w)) := by
    have := D.ntw.O_l (nch.twI w)
    rw [hl] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 this
  have huk : ¬ IsUnit (l : D.ntw.Ok (nch.twI w) (nch.k' w)) := by
    haveI := D.ntw.Ok_fin (nch.twI w) (nch.k' w)
    haveI : FaithfulSMul (D.ntw.O (nch.twI w)) (D.ntw.Ok (nch.twI w) (nch.k' w)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (D.ntw.Ok_inj _ _)
    intro h
    rw [← map_natCast (algebraMap (D.ntw.O (nch.twI w)) (D.ntw.Ok (nch.twI w) (nch.k' w)))] at h
    exact huO (IsUnit.of_map _ _ h)
  have huE : ¬ IsUnit (l : nch.Oe w) := by
    haveI := nch.Oe_loc w
    intro h
    rw [← map_natCast (algebraMap (D.ntw.Ok (nch.twI w) (nch.k' w)) (nch.Oe w))] at h
    exact huk (IsUnit.of_map _ _ h)
  have hu0 : algebraMap (nch.Oe w) (FractionRing (nch.Oe w)) (u : nch.Oe w) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u.ne_zero
  have hT0 : nch.kMapE w T ≠ 0 := (map_ne_zero _).2 hne
  have hprod := mul_ne_zero hu0 hT0
  rw [← hid] at hprod
  have hz0 : z ≠ 0 := (map_ne_zero _).1 (left_ne_zero_of_mul hprod)
  have hS1 : BlochKatoReduction.Gen.kMap D.ntw (nch.twI w) (nch.k' w) S ≠ 0 := (map_ne_zero _).1 (right_ne_zero_of_mul hprod)
  have hS0 : S ≠ 0 := (map_ne_zero _).1 hS1
  have hE : ∀ {x}, x ≠ 0 → BlochKatoReduction.Gen.vK (nch.Oe w) l (nch.kMapE w x) =
      BlochKatoReduction.Gen.vK (D.ntw.Ok (nch.twI w) (nch.k' w)) l x := fun hx =>
    vK_map (nch.kMapE w) (algebraMap _ _) (fun b => by
      unfold NChoice.kMapE IsFractionRing.map
      exact IsLocalization.map_eq _ b) l hlk huk hlE huE hx
  have hk : BlochKatoReduction.Gen.vK (D.ntw.Ok (nch.twI w) (nch.k' w)) l (BlochKatoReduction.Gen.kMap D.ntw (nch.twI w) (nch.k' w) S) =
      BlochKatoReduction.Gen.vK (D.ntw.O (nch.twI w)) l S :=
    vK_map _ (algebraMap _ _) (fun b => IsFractionRing.lift_algebraMap _ b) l hlO huO hlk huk hS0
  have hv := congrArg (BlochKatoReduction.Gen.vK (nch.Oe w) l) hid
  rw [vK_mul l (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod), vK_mul l hu0 hT0, vK_unit,
    hE hS1, hE hne, hk] at hv
  rw [hl] at hle
  have hz : BlochKatoReduction.Gen.vK (nch.Oe w) l (nch.embW w z) ≤ ((l : ℝ) ^ 2)⁻¹ := by linarith
  have hp := proportional (nch.embW w) (Formalism.DivisionValues.vw (D.plEq w)) (ordK (nch.Oe w)) (vw_mul _) ordK_mul
    (fun y hy h0 => ordK_nonneg_of_mem ((map_ne_zero _).2 hy) ((nch.embW_w w y).1 (by
      rw [D.val_eq w y hy, ← vw_eq_vAdd _ hy]
      exact_mod_cast h0))) hz0 hlL
  rw [map_natCast, ← map_natCast (algebraMap (nch.Oe w) (FractionRing (nch.Oe w))), ordK_algebraMap hlE] at hp
  have hvl : 0 ≤ Formalism.DivisionValues.vw (D.plEq w) (l : D.what₂.LL) := by
    have h := D.what₂.places.val_resChar w
    rw [D.val_eq w _ hlL, ← vw_eq_vAdd _ hlL] at h
    have h1 : Formalism.DivisionValues.vw (D.plEq w) (l : D.what₂.LL) = (D.what₂.places.ramIdx w : ℤ) := WithTop.coe_injective h
    rw [h1]
    positivity
  have hpos := ordR_pos hlE huE
  have hp' : (Formalism.DivisionValues.vw (D.plEq w) z : ℝ) =
      BlochKatoReduction.Gen.vK (nch.Oe w) l (nch.embW w z) * (Formalism.DivisionValues.vw (D.plEq w) (l : D.what₂.LL) : ℝ) := by
    rw [vK_eq, div_mul_eq_mul_div, eq_div_iff hpos.ne']
    exact_mod_cast hp.symm
  rw [hp', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hz (by exact_mod_cast hvl)
end GlobalTheory.TwistValBound
