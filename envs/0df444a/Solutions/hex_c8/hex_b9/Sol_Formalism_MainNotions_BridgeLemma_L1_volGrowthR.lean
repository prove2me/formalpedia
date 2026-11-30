-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.volGrowthR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:55.311167+00:00
-- url     : https://prove2.me/submissions/928557ca-cb2d-4168-be8d-52cbb0efbc78

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_6e.hex_65.Thm_Formalism_MainNotions_BridgeLemma_L1_hsR_cont
import Theorems.hex_01.hex_27.Thm_Formalism_MainNotions_BridgeLemma_L1_of_RL
import Theorems.hex_8c.hex_a7.Thm_Formalism_MainNotions_BridgeLemma_L1_RL_det
import Theorems.hex_59.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_L1_smallR
import Theorems.hex_85.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_L1_entryR
import Theorems.hex_d2.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_L1_O_bddR
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_19.hex_cc.Thm_Formalism_REAL_ball_finite_measure_holds
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_d0.hex_2b.Thm_Formalism_REAL_continuous_hs_real_place_taylor
import Theorems.hex_69.hex_ae.Thm_Formalism_REAL_determinant_character_mul
import Theorems.hex_de.hex_60.Thm_Formalism_REAL_determinant_character_mul_inv
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open Formalism.MainNotions.BridgeLemma.L1
variable {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (s : Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    muG ε {g | hsG g ≤ R ^ 2} ≤ ENNReal.ofReal (C * R ^ (2 * (n * Fintype.card (SgIx ε s)))) := by
  classical
  let Q := SgIx ε s
  let μ : Measure (UJ ε) := muG ε
  let lam : Measure (RE n Q) := Measure.addHaar
  let O : Set (RE n Q) := {x | hsR (Matrix.of x - P0 ε s) < 1 / 16}
  let r0 : ℝ := n + 2 * (5 / 2 * Real.sqrt n + 1 / 2) ^ 2
  let W : Set (UJ ε) := {k | hsG k ≤ r0}
  let N : ℕ := 2 * (n * Fintype.card Q)
  have hof : Continuous (fun x : RE n Q => (Matrix.of x : Matrix (Fin n) Q ℂ)) := continuous_id
  have hofs : Continuous (fun x : Matrix (Fin n) Q ℂ => (Matrix.of.symm x : RE n Q)) := continuous_id
  have hO_open : IsOpen O :=
    isOpen_lt (hsR_cont.comp (hof.sub continuous_const)) continuous_const
  have hO_pos : 0 < lam O := hO_open.measure_pos lam ⟨Matrix.of.symm (P0 ε s), by simp [O, hsR]⟩
  have hO_fin : lam O < ⊤ :=
    (measure_mono (fun x hx => O_bddR hx)).trans_lt measure_closedBall_lt_top
  have hW_fin : μ W < ⊤ := ball_finite_measure_holds n ε r0
  have hB_fin : lam (ball 0 1) < ⊤ := measure_ball_lt_top
  set K : ENNReal := μ W * lam (ball 0 1) / lam O with hK
  have hK_fin : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top hW_fin.ne hB_fin.ne) hO_pos.ne'
  refine ⟨K.toReal * (Real.sqrt n + 1) ^ N, by positivity, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  set ρ : ℝ := R * (Real.sqrt n + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set S : Set (UJ ε) := {g | hsG g ≤ R ^ 2} with hS
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)) continuous_const).measurableSet
  let Φ : UJ ε × RE n Q → RE n Q := fun p => RL (coeMatrixAlt ε p.1⁻¹) p.2
  have hΦ : Continuous Φ := by
    show Continuous fun p : UJ ε × RE n Q =>
      (Matrix.of.symm (coeMatrixAlt ε p.1⁻¹ * Matrix.of p.2) : RE n Q)
    exact hofs.comp (((continuous_coeMatrix ε).comp (continuous_inv.comp continuous_fst)).matrix_mul
      (hof.comp continuous_snd))
  let T : Set (UJ ε × RE n Q) := {p | hsG p.1 ≤ R ^ 2} ∩ Φ ⁻¹' O
  have hT : MeasurableSet T :=
    (isClosed_le ((continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε)).comp continuous_fst)
      continuous_const).measurableSet.inter (hO_open.preimage hΦ).measurableSet
  have h1 : (μ.prod lam) T = μ S * lam O := by
    rw [Measure.prod_apply hT]
    have : ∀ g, lam (Prod.mk g ⁻¹' T) = S.indicator (fun _ => lam O) g := by
      intro g
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem hg]
        have hdet : LinearMap.det (RL (Q := Q) (coeMatrixAlt ε g⁻¹)) = 1 := RL_det (g⁻¹).2
        have e : Prod.mk g ⁻¹' T = RL (Q := Q) (coeMatrixAlt ε g⁻¹) ⁻¹' O := by
          ext x
          simp only [T, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Φ]
          exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
        rw [e, Measure.addHaar_preimage_linearMap lam (by rw [hdet]; exact one_ne_zero), hdet]
        simp
      · rw [Set.indicator_of_notMem hg]
        have e : Prod.mk g ⁻¹' T = ∅ := by
          ext x
          simp only [T, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h => absurd h hg
        rw [e, measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const hS_meas, mul_comm]
  have h2 : (μ.prod lam) T ≤ μ W * lam (closedBall 0 ρ) := by
    rw [Measure.prod_apply_symm hT]
    calc ∫⁻ x, μ ((fun g => (g, x)) ⁻¹' T) ∂lam
        ≤ ∫⁻ x, (closedBall (0 : RE n Q) ρ).indicator (fun _ => μ W) x ∂lam := by
          refine lintegral_mono fun x => ?_
          by_cases hne : ((fun g => (g, x)) ⁻¹' T).Nonempty
          · obtain ⟨h, hh⟩ := hne
            have hh1 : hsG h ≤ R ^ 2 := hh.1
            have hh2 : hsR (Matrix.of (RL (coeMatrixAlt ε h⁻¹) x) - P0 ε s) < 1 / 16 := hh.2
            rw [of_RL] at hh2
            have hx : x ∈ closedBall (0 : RE n Q) ρ := by
              rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ0]
              intro i
              rw [pi_norm_le_iff_of_nonneg hρ0]
              intro j
              have := entryR (g := coeMatrixAlt ε h) hR0 hh1 hh2 i j
              rw [← Matrix.mul_assoc, determinant_character_mul_inv, Matrix.one_mul] at this
              exact this
            rw [Set.indicator_of_mem hx]
            calc μ ((fun g => (g, x)) ⁻¹' T) ≤ μ ((fun g => h⁻¹ * g) ⁻¹' W) := by
                  refine measure_mono fun g hg => ?_
                  have hg2 : hsR (Matrix.of (RL (coeMatrixAlt ε g⁻¹) x) - P0 ε s) < 1 / 16 := hg.2
                  rw [of_RL] at hg2
                  show hs (coeMatrixAlt ε (h⁻¹ * g)) ≤ r0
                  refine smallR (h⁻¹ * g).2 hg2 hh2 ?_
                  rw [determinant_character_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (coeMatrixAlt ε h⁻¹),
                    determinant_character_mul_inv, Matrix.mul_one]
              _ = μ W := measure_preimage_mul μ h⁻¹ W
          · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
            exact bot_le
      _ = μ W * lam (closedBall 0 ρ) := lintegral_indicator_const measurableSet_closedBall _
  have hfr : Module.finrank ℝ (RE n Q) = N := by
    simp [RE, N, Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring
  have h3 : lam (closedBall 0 ρ) = ENNReal.ofReal (ρ ^ N) * lam (ball 0 1) := by
    rw [Measure.addHaar_closedBall lam _ hρ0, hfr]
  have h4 : μ S * lam O ≤ K * ENNReal.ofReal (ρ ^ N) * lam O := by
    rw [← h1]
    refine h2.trans (le_of_eq ?_)
    rw [h3, hK, div_eq_mul_inv]
    have : (lam O)⁻¹ * lam O = 1 := ENNReal.inv_mul_cancel hO_pos.ne' hO_fin.ne
    calc μ W * (ENNReal.ofReal (ρ ^ N) * lam (ball 0 1))
        = μ W * (ENNReal.ofReal (ρ ^ N) * lam (ball 0 1)) * ((lam O)⁻¹ * lam O) := by
          rw [this, mul_one]
      _ = _ := by ring
  have h5 : μ S ≤ K * ENNReal.ofReal (ρ ^ N) :=
    (ENNReal.mul_le_mul_iff_left hO_pos.ne' hO_fin.ne).1 h4
  refine h5.trans (le_of_eq ?_)
  rw [hρ, mul_pow, ← ENNReal.ofReal_toReal hK_fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring
end Formalism.MainNotions.BridgeLemma.L1
