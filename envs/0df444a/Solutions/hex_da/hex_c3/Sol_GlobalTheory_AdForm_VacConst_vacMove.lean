-- Prove2me | solution 1 for GlobalTheory.AdForm.VacConst.vacMove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:55.267579+00:00
-- url     : https://prove2.me/submissions/f87d917c-00ed-4d7f-accd-e74132c28332

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChainStatement
import Definitions.hex_86.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroMoveConstantStatement
import Definitions.hex_fe.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveSplitSupportInvariantStatement
import Definitions.hex_38.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariantStatement
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariantStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecompositionStatement
import Definitions.hex_35.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitInduction
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_AdForm_VacConst_suppAt_one
import Theorems.hex_d0.hex_9f.Thm_GlobalTheory_AdForm_VacConst_split_induction
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_LeviSplitChar_suppAt_one
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_80.hex_42.Thm_GlobalTheory_T_exists_nonzero_move_constant
import Theorems.hex_3b.hex_04.Thm_GlobalTheory_T_move_compact_level_invariant
import Theorems.hex_29.hex_70.Thm_GlobalTheory_T_move_rational_invariant
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_T_move_split_support_invariant
import Theorems.hex_58.hex_42.Thm_GlobalTheory_T_standard_pair_along_chain
import Theorems.hex_2b.hex_d3.Thm_GlobalTheory_T_strong_approximation_decomposition
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_59.hex_70.Thm_GlobalTheory_WeilUniq_suppAt_one
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.VacConst
namespace GlobalTheory.AdForm.VacConst
theorem _root_.solution : GlobalTheory.Published.StrongApproxSU → ∀ {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (w : World I l Z) (u : B.Word) (A : ColDat I l Z u (w.C.herm.base.Ch u)) ψ θ, A.Is (w.C.forms u) ψ θ → ∀ (i : ℕ) (hi : i + 1 ≤ B.R.m), A.VacMove θ i hi := by
  intro hSA B X I l Z w u A ψ θ hA i hi
  obtain ⟨c₀, hc, h1⟩ := GlobalTheory.T.exists_nonzero_move_constant I l Z w u A ψ θ hA i hi
  have hstd := (GlobalTheory.T.standard_pair_along_chain I l Z w u A ψ θ hA i hi).1
  refine ⟨c₀, hc, fun g hg h hh => ?_⟩
  obtain ⟨r, s, k, hr, hs, hk, hkL, rfl⟩ :=
    GlobalTheory.T.strong_approximation_decomposition hSA _ _ _ (rankN (I.rec7 l Z) i (Nat.le_of_succ_le hi)) hstd.gS g hg
  obtain ⟨r', s', k', hr', hs', hk', hkL', rfl⟩ :=
    GlobalTheory.T.strong_approximation_decomposition hSA _ _ _ (rankN (I.rec7 l Z) (i + 1) hi) hstd.gT h hh
  have h2 := GlobalTheory.T.move_compact_level_invariant I l Z w u A ψ θ hA i hi c₀ 1 1 (one_mem _) (one_mem _) h1 k hk k' hk' hkL hkL'
  rw [one_mul, one_mul] at h2
  have h3 := split_induction _ (fun g => A.MoveAt θ i hi c₀ g k') (fun g hg H e he t ht => by
    have := GlobalTheory.T.move_split_support_invariant I l Z w u A ψ θ hA i hi c₀ g k' hg hk' H e he t 1 ht (suppAt_one e _)
    rwa [one_mul] at this) hs
  have hsk := mul_mem h3.1 hk
  have h4 := split_induction _ (fun h => A.MoveAt θ i hi c₀ (s * k) h) (fun h hh H e he t ht => by
    have := GlobalTheory.T.move_split_support_invariant I l Z w u A ψ θ hA i hi c₀ (s * k) h hsk hh H e he 1 t (suppAt_one e _) ht
    rwa [one_mul] at this) hs'
  have h5 := GlobalTheory.T.move_rational_invariant I l Z w u A ψ θ hA i hi c₀ _ _ hsk (mul_mem h4.1 hk') (h4.2 k' hk' (h3.2 k hk h2)) r r' hr hr'
  rw [mul_assoc, mul_assoc]
  exact h5
end GlobalTheory.AdForm.VacConst
