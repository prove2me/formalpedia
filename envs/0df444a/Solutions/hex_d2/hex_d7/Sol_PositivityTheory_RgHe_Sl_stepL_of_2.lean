-- Prove2me | solution 2 for PositivityTheory.RgHe.Sl.stepL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:43.047865+00:00
-- url     : https://prove2.me/submissions/c41d6c13-6e43-4cf0-811b-4c121c787ea2

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Theorems.hex_c6.hex_80.Thm_PositivityTheory_RgHe_Sl_corner_val
import Theorems.hex_e9.hex_7d.Thm_PositivityTheory_RgHe_Sl_intertw_adj
import Theorems.hex_97.hex_f5.Thm_PositivityTheory_RgHe_Sl_pt_id
import Theorems.hex_69.hex_c0.Thm_PositivityTheory_RgHe_Sl_exists_ds
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_df.hex_29.Thm_PositivityTheory_UnitaryDecomposition_X4_emb
import Theorems.hex_b0.hex_f5.Thm_PositivityTheory_UnitaryDecomposition_schur_haar
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj
import Theorems.hex_17.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_gap
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Sl
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter PositivityTheory.UnitaryDecomposition.Com
namespace PositivityTheory.RgHe.Sl
theorem _root_.solution (hMo : Models) (hOI : OfInt) (hSe : Seed) (hD : DecEx2) : StepL := by
  intro n ε lam ε' mu e hG s hG' hne hocc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨H, i1, i2, π, hπ⟩ := exists_ds (n + 1) ε lam hG.hc _ (by push_cast; exact hG.gap) (by
    push_cast; nlinarith [pow_pos (show (0 : ℝ) < n + 1 by linarith) 2, pow_pos (show (0 : ℝ) < n + 1 by linarith) 3])
  obtain ⟨H', i3, i4, σ, hσ⟩ := exists_ds n ε' mu hG.hc' _ hG.gap' (by
    nlinarith [pow_pos (show (0 : ℝ) < n + 1 by linarith) 2, pow_pos (show (0 : ℝ) < n + 1 by linarith) 3])
  haveI : CompleteSpace H := hπ.1
  haveI : CompleteSpace H' := hσ.1
  obtain ⟨j, hj0, hj⟩ := hocc H H' π σ hπ hσ
  obtain ⟨-, -, w, hw, hw1⟩ := PositivityTheory.UnitaryDecomposition.X4.emb.2.2.2 ε' mu σ (muG ε') inferInstance hG.hc' hσ
  obtain ⟨κ, hκ⟩ := schur_haar hσ (muG ε')
  obtain ⟨-, i, η, hin, hiH, hη, hηw, hid⟩ := hSe n ε lam ε' mu e hG H H' π σ (muG ε') inferInstance hπ hσ
    ⟨j, hj0, hj⟩ κ hκ w hw hw1
  obtain ⟨X, hXS, hXκ⟩ := hD (n + 1) ε lam H π hG.neg ⟨zi e, hG.fits.1⟩ hG.hc hπ (by push_cast; exact hG.gap)
  have hs : s ∈ X.S := (hXS s).2 hG'.hc
  have hP := intertw_adj hG.fits hπ hσ i hin hiH
  have hcor := corner_val hG.fits hG.hc hG.hc' hπ hσ X s hs (hXκ s) _ hP η hη
  set dd : ℂ := ∏ j ∈ univ.erase s, ((lam j - lam s : ℝ) : ℂ) with hdd
  set γ : ℂ := ∏ j, ((mu j - lam s + 1 / 2 : ℝ) : ℂ) with hγd
  set b := X.pr s (Pi.single (zi e) η) with hb
  set y0 := X.p s (Pi.single (zi e) η) (zi e) with hy0d
  have hγ : γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => Complex.ofReal_ne_zero.2 fun h0 => hne k (by linarith)
  have hw' : dd * ⟪i w, y0⟫_ℂ = γ * ⟪i w, η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right i w y0, ← ContinuousLinearMap.adjoint_inner_right i w η,
      ← inner_smul_right, ← inner_smul_right, hcor]
  have hηw' : ⟪i w, η⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm]; exact (map_ne_zero (starRingEnd ℂ)).2 hηw
  have hy0 : ⟪i w, y0⟫_ℂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hw'
    exact mul_ne_zero hγ hηw' hw'.symm
  have hpt : ∀ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ * X.c s =
      conj ⟪w, σ (um h) w⟫_ℂ * ⟪η, π (emb e (um h)) y0⟫_ℂ := fun h => by
    rw [mul_assoc, mul_comm _ (X.c s), pt_id hG.fits hπ X s hs η hη h]
  have hI : (∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ ∂(muG ε')) * X.c s =
      κ * (⟪η, i w⟫_ℂ * ⟪i w, y0⟫_ℂ) := by
    rw [← integral_mul_const]
    exact (integral_congr_ae (.of_forall hpt)).trans (hid y0)
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.1.ne'
  have hI0 : (∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪b, X.πs s (emb e (um h)) b⟫_ℂ ∂(muG ε')) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hI
    exact mul_ne_zero hκ0 (mul_ne_zero hηw hy0) hI.symm
  obtain ⟨j', hj'0, hj'⟩ := hOI n ε (lam - Pi.single s 1) ε' mu e hG' (X.Hs s) H' (X.πs s) σ (muG ε') inferInstance
    (X.ds s hs).2 hσ w hw hw1 b b hI0
  exact (hMo n ε (lam - Pi.single s 1) ε' mu e hG').1 ⟨X.Hs s, H', inferInstance, inferInstance, inferInstance, inferInstance,
    X.πs s, σ, (X.ds s hs).2, hσ, j', hj'0, hj'⟩
end PositivityTheory.RgHe.Sl
