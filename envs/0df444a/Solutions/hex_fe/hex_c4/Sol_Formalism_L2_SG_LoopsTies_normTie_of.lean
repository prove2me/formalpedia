-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.normTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:41:02.123288+00:00
-- url     : https://prove2.me/submissions/8f1d1df9-a8ff-483d-8bb1-fa9d67d76dff

import Mathlib
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Definitions.hex_ab.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsEv
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Theorems.hex_8a.hex_7a.Thm_Formalism_L2_SG_LoopsTies_rpow_negNat
import Theorems.hex_50.hex_dd.Thm_Formalism_L2_SG_LoopsTies_two_frameExp
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_SG_LoopsTies_leadMinor_mem
import Theorems.hex_47.hex_9a.Thm_Formalism_L2_SG_LoopsTies_gval_mem
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_c5.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_prod_sq_ge
import Theorems.hex_04.hex_f8.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_rd_pos
import Theorems.hex_40.hex_b0.Thm_Formalism_MainNotions_InterlacingSignCuts_prod_places
import Theorems.hex_3d.hex_f8.Thm_Formalism_MainNotions_S_Pv_HH_absGz_eq
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_79.hex_e2.Thm_PI_ScalarPairDr_W_G_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.L2.SG.NGCut.LeadingMinorIntegrality
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.LoopsTies
theorem _root_.solution (T : TermTie D) {u u' : D.what₂.Word}
    (hX : ∀ t : D.s.Term u u', XLam (T.abelian₂ t) (T.fl t) = XS D (T.fl t).fl ∧
      XLam (T.abelian₂ t) (T.fl' t) = XS D (T.fl' t).fl)
    (hPos : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t →
      ∀ τ, 0 ≤ Formalism.MainNotions.S.Cnt.Gz D (Tu D u) (Tu D u') (BridgeLemma₂.termGramMatrix T t) τ) :
    BridgeLemma₂.wordPairNormRelation T u u' := by
  have hrd := rd_pos (D := D)
  intro t hG hrel
  refine ⟨?_, ?_⟩
  ·
    set N := D.R.rS * (D.R.rS + 1) with hN
    obtain ⟨o, ho, eo⟩ := gval_mem T t (hX t).1 (hX t).2
    have hG0 : (o : D.host.E) ≠ 0 := by
      rw [eo]; intro h; apply hG
      have := T.G_eq t
      rw [h] at this
      exact (algebraMap D.host.F D.host.E).injective (by rw [this, map_zero])
    have hsq := prod_sq_ge (2 * N) o ho hG0
    have h2 : ∏ w : InfinitePlace D.host.E, w (o : D.host.E) ^ 2 = ∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2 := by
      rw [Formalism.MainNotions.InterlacingSignCuts.prod_places D]
      rfl
    rw [h2] at hsq
    set P := ∏ τ, ‖embS D τ (o : D.host.E)‖ with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hPge : (D.host.rdE ^ D.R.f) ^ (2 * N) ≤ P := by
      have e1 : ((D.host.rdE ^ D.R.f) ^ (2 * N)) ^ 2 = (D.host.rdE ^ D.R.f) ^ (2 * (2 * N)) := by
        rw [← pow_mul, mul_comm]
      have e2 : P ^ 2 = ∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2 := by rw [hP, Finset.prod_pow]
      have h := Real.sqrt_le_sqrt (show ((D.host.rdE ^ D.R.f) ^ (2 * N)) ^ 2 ≤ P ^ 2 by rw [e1, e2]; exact hsq)
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hP0] at h
    have hW : Formalism.MainNotions.S.Pv.HH.wG D ^ 2 = (D.host.rdE ^ (2 * N))⁻¹ := by
      unfold Formalism.MainNotions.S.Pv.HH.wG
      have e : (2 * (frameExp D.R.rS D.R.rS : ℝ)) = ((2 * frameExp D.R.rS D.R.rS : ℕ) : ℝ) := by push_cast; ring
      rw [e, rpow_negNat hrd, two_frameExp D.R.rS (Nat.le_succ _),
        show 2 * D.R.rS + 1 - D.R.rS = D.R.rS + 1 by omega, ← hN, inv_pow, ← pow_mul, mul_comm N 2]
    have habs : ∀ τ, Formalism.MainNotions.S.Cnt.Gz D (Tu D u) (Tu D u') (BridgeLemma₂.termGramMatrix T t) τ =
        ‖embS D τ (o : D.host.E)‖ * Formalism.MainNotions.S.Pv.HH.wG D ^ 2 := by
      intro τ
      have h := Formalism.MainNotions.S.Pv.HH.absGz_eq D (T.fl t).fl (T.fl' t) τ
      rw [abs_of_nonneg (hPos t hG hrel τ)] at h
      rw [eo]
      exact h
    rw [Finset.prod_congr rfl fun τ _ => habs τ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      D.what₂.card_Tau, ← hP, hW]
    calc (1 : ℝ) = (D.host.rdE ^ D.R.f) ^ (2 * N) * ((D.host.rdE ^ (2 * N))⁻¹) ^ D.R.f := by
          rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm D.R.f (2 * N), mul_inv_cancel₀ (by positivity)]
      _ ≤ P * ((D.host.rdE ^ (2 * N))⁻¹) ^ D.R.f := mul_le_mul_of_nonneg_right hPge (by positivity)
  ·
    intro l hl hD
    obtain ⟨o, ho, eo⟩ := leadMinor_mem T t (hX t).1 (hX t).2 l hl
    have hD0 : (o : D.host.E) ≠ 0 := by rw [eo]; exact hD
    have hsq := prod_sq_ge (l * (2 * D.R.rS + 1 - l)) o ho hD0
    have h2 : ∏ w : InfinitePlace D.host.E, w (o : D.host.E) ^ 2 = ∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2 := by
      rw [Formalism.MainNotions.InterlacingSignCuts.prod_places D]
      rfl
    rw [h2] at hsq
    have hw : D.host.rdE ^ (-(2 * (frameExp D.R.rS l : ℝ))) = (D.host.rdE ^ (l * (2 * D.R.rS + 1 - l)))⁻¹ := by
      have e : (2 * (frameExp D.R.rS l : ℝ)) = ((2 * frameExp D.R.rS l : ℕ) : ℝ) := by push_cast; ring
      rw [e, rpow_negNat hrd, two_frameExp l hl]
    have habs : ∀ τ, Formalism.MainNotions.S.Cnt.absDl D (BridgeLemma₂.termGramMatrix T t) l τ ^ 2 =
        ‖embS D τ (o : D.host.E)‖ ^ 2 * ((D.host.rdE ^ (l * (2 * D.R.rS + 1 - l)))⁻¹) ^ 2 := by
      intro τ
      unfold Formalism.MainNotions.S.Cnt.absDl absReal
      rw [hw, ← eo, mul_pow]
    rw [Finset.prod_congr rfl fun τ _ => habs τ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      D.what₂.card_Tau]
    set m := l * (2 * D.R.rS + 1 - l)
    calc (1 : ℝ) = (D.host.rdE ^ D.R.f) ^ (2 * m) * (((D.host.rdE ^ m)⁻¹) ^ 2) ^ D.R.f := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, show D.R.f * (2 * m) = m * (2 * D.R.f) by ring,
            mul_inv_cancel₀ (by positivity)]
      _ ≤ (∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2) * (((D.host.rdE ^ m)⁻¹) ^ 2) ^ D.R.f :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
end Formalism.L2.SG.LoopsTies
