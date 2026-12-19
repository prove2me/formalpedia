-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.twStep_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:17:22.750042+00:00
-- url     : https://prove2.me/submissions/97e8eab5-08e9-4d4b-9332-abddc56869f7

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartsTupleTrivQ
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePointStatement
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnChartsStatement
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_70.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStepStatement
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimesStatement
import Definitions.hex_c1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTupleStatement
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
import Definitions.hex_1e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroFormsIdentificationReferenceTupleEqSelfStatement
import Definitions.hex_86.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoStabTrivial
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosetsStatement
import Definitions.hex_fd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlacesStatement
import Definitions.hex_fb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceTwistedChainsFormsClassesStatement
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_Mem_Col2_TC_reads_lb_eq
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_8b.hex_31.Thm_GlobalTheory_Mem_Col2_TC_ChTw_charts_tuple_trivQ
import Theorems.hex_4d.hex_9d.Thm_GlobalTheory_T_not_twistPlace_referenceTuple
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_T_twistPlaces_prime_to_levelAndTypePrimes
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped TensorProduct
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
variable {I l Z}
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution (hok : I.Ok) (pins : TC.Pins B X) {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
    {Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} (u : B.Word) (a : I.ι) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ B.R.m)
    (hQ : ∀ v, v ∈ Q ↔ I.UnderQ a v)
    (hF : ∀ u, I.StdF l Z u (F u)) (hC : CarH H F) : Nonempty (TwStep I l Z H F Q u a i) := by
  have hoff : ∀ v ∈ Q, ((B.T u : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal ∧ ∀ j, (((I.rec7 l Z).host.g j : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal :=
    fun v hv => GlobalTheory.T.twistPlaces_prime_to_levelAndTypePrimes I hok l u a v ((hQ v).1 hv)
  have hi : i ≤ B.R.m := le_of_succ_m h2
  by_cases ha : a = I.mu0
  · subst ha
    have hr0 := (hF u).mid i h1 h2
    let K : ∀ β : H.Ch u i, LevelChart (I.rec7 l Z) (B.T u) (badQ (I.rec7 l Z) Q) i hi
        (fun c : {c // H.chOf u i c = β} => (I.chain l u I.mu0).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u I.mu0 i c.1)) :=
      fun β => chartWiden Set.subset_union_left ((F u).ch i h1 h2 β)
    refine ⟨twStep_mk hok pins u I.mu0 i h1 hi hoff (H.Ch u i) (H.ChFin u i) (H.chOf u i) id K hr0
      (fun _ => hr0.elim fun k hk => ⟨k, hk, fun _ v hv => absurd hv (GlobalTheory.T.not_twistPlace_referenceTuple I hok v)⟩) (fun β => ?_) (fun β v _ => ?_) (fun _ _ β v _ => rfl)
      (fun e => by omega) (fun h => absurd rfl h) (fun _ _ β κ κ' e _ => ?_)⟩
    · exact (hC.carC u i h1 h2 β).Lb_eq
    · exact (hC.carC u i h1 h2 β).Uloc_eq v
    · have : κ = κ' := Subtype.ext e
      subst this
      rfl
  · obtain ⟨Ch, fin, chOf, K, g, hrQ, hp⟩ := GlobalTheory.Mem.Col2.TC.ChTw.charts_tuple_trivQ I hok pins l Z u a Q i hi (H.Ch u i) (H.chOf u i) ((F u).ch i h1 h2) h1 (by omega) hQ
      ((hF u).mid i h1 h2)
    have hr : I.ReadsK l Z u a i hi chOf K := hrQ.elim fun k hk => ⟨k, hk.1⟩
    have hoU : ∀ β v, v ∉ Q → (K β).lev.Uloc v = ((F u).ch i h1 h2 (g β)).lev.Uloc v := fun β v hv => (hp β).1 v hv
    refine ⟨twStep_mk hok pins u a i h1 hi hoff Ch fin chOf g K hr (fun _ => hrQ) (fun β => ?_) (fun β v hv => ?_) (fun _ _ β v hv => hoU β v hv)
      (fun e => by omega) (fun _ β => (hp β).2.1) (fun _ _ β κ κ' e hv => (hp β).2.2 κ κ' e hv)⟩
    · rw [reads_lb_eq hr ((hF u).mid i h1 h2) β (g β)]
      exact (hC.carC u i h1 h2 (g β)).Lb_eq
    · rw [hoU β v hv]
      exact (hC.carC u i h1 h2 (g β)).Uloc_eq v
end GlobalTheory.Mem.Col2.TC
