-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.T.cbcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:35:38.197704+00:00
-- url     : https://prove2.me/submissions/74f53696-fc56-44de-aede-c7cdca912432

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_83.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_NormCharPowHolds
import Definitions.hex_26.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Cbcc
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_a7.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_nonempty
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_73.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_Good_nonempty
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_6d.hex_c2.Thm_Formalism_L2_Herm_ClassTie_nonempty
import Theorems.hex_17.hex_52.Thm_Formalism_L2_SG_Pf_AlTieFD_not_both
import Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
import Theorems.hex_14.hex_ee.Thm_Formalism_L2_Th1_H_TripleData_swap
import Theorems.hex_c9.hex_e8.Thm_Formalism_MainNotions_Gaps_LG_not_both
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_AdelicFrame_exists_generator
import Theorems.hex_96.hex_2a.Thm_GlobalTheory_CMCurveCompare_exists_generator
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_cc.hex_32.Thm_GlobalTheory_DefLift_Gen_exists_generator
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_11.hex_12.Thm_GlobalTheory_FiltrationEquivalenceRelation_swap
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_IndivisibleSection_exists_generator
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_KeyOnPol_exists_generator
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ae.hex_cc.Thm_GlobalTheory_Mem_Lift_GenZero_exists_generator
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_df.hex_9e.Thm_GlobalTheory_Prism_IsAinf_exists_generator
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_PtCore_EpsAll_exists_generator
import Theorems.hex_f7.hex_a0.Thm_GlobalTheory_ResidueExtension_exists_generator
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_a0.hex_e3.Thm_GlobalTheory_SplitHomLattice_exists_generator
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_3a.hex_3e.Thm_GlobalTheory_TameKummer_exists_generator
import Theorems.hex_36.hex_ef.Thm_GlobalTheory_ThetaLocal_exists_generator
import Theorems.hex_28.hex_db.Thm_GlobalTheory_Triple_Reading_nonempty
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_4a.hex_70.Thm_GroundTheory_LocalField_NormalLatticeData_nonempty
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_62.hex_b3.Thm_PositivityTheory_AdelicQuotientData_PKLt1_pos
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_f0.hex_01.Thm_UpperTheory_CBC_SmoothnessOfSatakeParameters_not_both
import Theorems.hex_df.hex_96.Thm_UpperTheory_ConvolutionTheory_R_fibre_holds
import Theorems.hex_2b.hex_f5.Thm_UpperTheory_ConvolutionTheory_R_twoParts_holds
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField in
private theorem not_both (F : Type) [Field F] [NumberField F] (h : IsTotallyReal F) (h' : IsTotallyComplex F) : False := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact (InfinitePlace.not_isReal_iff_isComplex.2 (h'.isComplex v)) (h.isReal v)
end

set_option autoImplicit false

open NumberField
namespace UpperTheory.ConvolutionTheory.T
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.T.Places → UpperTheory.ConvolutionTheory.T.LiftStep → UpperTheory.ConvolutionTheory.T.LiftAll → UpperTheory.ConvolutionTheory.T.DescStep → UpperTheory.ConvolutionTheory.T.SplitStrong → UpperTheory.V.Z.Bc.CBCc := by
  intro hPl hLS hLA hDS hSS K M _ _ _ _ _ _ hp hK n hn
  haveI := hK
  haveI hM : IsTotallyComplex M := isTotallyComplex_of_algebra K M
  haveI : Fact (Module.finrank K M).Prime := ⟨hp⟩
  haveI : FiniteDimensional K M := Module.finite_of_finrank_pos hp.pos
  haveI : IsCyclic (M ≃ₐ[K] M) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank K M)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := M ≃ₐ[K] M)
  refine ⟨fun π => ?_, fun P hP => ?_, fun π P _ hw => UpperTheory.ConvolutionTheory.R.fibre_holds K M hp n hn π P hw⟩
  · rcases π with @⟨_, π⟩ | @⟨hR, π⟩
    swap
    · exact (not_both K hR hK).elim
    rcases hLS K M σ hσ hp n hn (fun m hm _ => hLA K M σ hσ hp m hm) π with ⟨ι, _, m, Q, hm, h2, hw⟩ | ⟨P, ⟨h1, h2⟩, h3⟩
    · obtain ⟨η, hη, e⟩ := UpperTheory.ConvolutionTheory.R.twoParts_holds K M hp n _ ι m Q hn hm h2 hw
      exact Or.inl ⟨η, hη, Quotient.exact e⟩
    · exact Or.inr ⟨.cx P, h1, fun τ m h => (h2 τ m).1 h, hSS K M σ hσ hp n hn π P h3 h1⟩
  · rcases P with @⟨_, P⟩ | @⟨hR, P⟩
    swap
    · exact (not_both M hR hM).elim
    obtain ⟨hinf, -, hne, -⟩ := hPl K M hp
    obtain ⟨v, hv⟩ := hinf.nonempty
    obtain ⟨w⟩ := hne v
    obtain ⟨π, ⟨h1, h2⟩, -⟩ := hDS K M σ hσ hp n hn P hP v w hv
    exact ⟨.cx π, h1, fun τ m h => (h2 τ m).2 h, hSS K M σ hσ hp n hn π P hP h1⟩
end UpperTheory.ConvolutionTheory.T
