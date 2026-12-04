-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.slice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:29.22038+00:00
-- url     : https://prove2.me/submissions/124c4954-3464-42ce-a134-b95bccae1b41

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_90.hex_69.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bumpG_nonneg
import Theorems.hex_f1.hex_9d.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_bumpG_eq_one
import Theorems.hex_3d.hex_e7.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_fmoc_Xi
import Theorems.hex_e4.hex_c8.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_detM_zero
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_c2.hex_bc.Thm_Formalism_FourierDecayAlt_P_JCTx6_Pos_cont_DjU
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_3d.hex_60.Thm_Formalism_FourierDecayAlt_P_PBE_isCompact_gN_le
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_61.hex_40.Thm_Formalism_FourierDecayAlt_P_Ux10_DjU_gaXi
import Theorems.hex_c6.hex_68.Thm_Formalism_FourierDecayAlt_P_Ux10_det_hMat_ne
import Theorems.hex_d3.hex_18.Thm_Formalism_FourierDecayAlt_P_Ux10_gaXi_mem
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_24.hex_c1.Thm_Formalism_FourierDecayAlt_P_Ux6_norm_le_gN_Rn
import Theorems.hex_4b.hex_c6.Thm_Formalism_FourierDecayAlt_P_Ux8_cont_DjU
import Theorems.hex_64.hex_99.Thm_Formalism_FourierDecayAlt_P_aux_statement_17
import Theorems.hex_ff.hex_3b.Thm_Formalism_FourierDecayAlt_P_block3_apply_embedding
import Theorems.hex_91.hex_a7.Thm_Formalism_FourierDecayAlt_P_hat_z_on_slice
import Theorems.hex_c1.hex_6c.Thm_Formalism_FourierDecayAlt_P_level_determinant_z
import Theorems.hex_3b.hex_cf.Thm_Formalism_FourierDecayAlt_P_radical_parametrisation
import Theorems.hex_a7.hex_b7.Thm_Formalism_FourierDecayAlt_P_slice_membership
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_93.hex_d9.Thm_PI_UnitaryGroupMassFormula_UsCost_det_hMat_ne
import Theorems.hex_33.hex_09.Thm_PI_UnitaryGroupMassFormula_UsCost_gaXi_mem
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (hp : 1 ≤ p) (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (H : B.Mat k (p + 0 + ρ) → E)
    (hHc : ContinuousOn H {x | x ∈ B.GV k (p + 0 + ρ) ∧ U.DjU k (p + 0) ρ x ≠ 0}) (R : ℝ)
    (hR : ∀ x ∈ B.GV k (p + 0 + ρ), H x ≠ 0 → B.gN x ≤ R) :
    ∃ M C R' : ℝ, 0 ≤ M ∧
      Integrable (fun ξ : U.Xi k p 0 ρ σ => M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) ξ)
        (U.muXi k p 0 ρ σ) ∧ ∀ (ξ : U.Xi k p 0 ρ σ) (Z : G.Mat 0) (γ : B.Mat k ρ), γ ∈ B.GV k ρ →
      ‖H (U.gaXi k ρ σ d ξ Z γ)‖ ≤
        M * (Metric.closedBall (0 : U.Xi k p 0 ρ σ) C).indicator (fun _ => (1 : ℝ)) ξ * bumpG R' γ := by
  obtain ⟨C1, hC1⟩ := Formalism.FourierDecayAlt.P.block3_apply_embedding k (p + 0) ρ hp
  obtain ⟨C2, hC2⟩ := Formalism.FourierDecayAlt.P.aux_statement_17 p 0 σ d hd
  set δ0 : ℂ := (U.hMat σ d).det with hδ0
  have hδ0ne : δ0 ≠ 0 := Formalism.FourierDecayAlt.P.Ux10.det_hMat_ne σ d hd
  set m0 : ℝ := min 1 ‖δ0‖ with hm0
  have hm0pos : 0 < m0 := lt_min one_pos (norm_pos_iff.mpr hδ0ne)
  set K : Set (B.Mat k (p + 0 + ρ)) := B.GV k (p + 0 + ρ) ∩ {x | B.gN x ≤ R} ∩ {x | U.DjU k (p + 0) ρ x = δ0}
    with hKdef
  have hK : IsCompact K := by
    refine ((Formalism.FourierDecayAlt.P.PBE.isCompact_gN_le k (p + 0 + ρ) R).inter_left
      (Formalism.FourierDecayAlt.P.unitary_group_closed k (p + 0 + ρ)).closed).inter_right ?_
    exact isClosed_eq (Formalism.FourierDecayAlt.P.JCTx6.Pos.cont_DjU k (p + 0) ρ) continuous_const
  have hKsub : K ⊆ {x | x ∈ B.GV k (p + 0 + ρ) ∧ U.DjU k (p + 0) ρ x ≠ 0} := by
    rintro x ⟨⟨hx1, -⟩, hx3⟩
    exact ⟨hx1, by rw [Set.mem_setOf_eq.mp hx3]; exact hδ0ne⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hHc.mono hKsub)
  set c1 : ℝ := max C1 0 with hc1
  set c2 : ℝ := max C2 0 with hc2
  have hc1n : 0 ≤ c1 := le_max_right _ _
  have hc2n : 0 ≤ c2 := le_max_right _ _
  set R0 : ℝ := max R 0 with hR0
  have hR0n : 0 ≤ R0 := le_max_right _ _
  set B1 : ℝ := c1 * R0 ^ (p + 0) / m0 with hB1
  set B2 : ℝ := c2 * (c1 * R0) ^ p with hB2
  refine ⟨max M 0, max B1 B2, c1 * R0 ^ (2 * (p + 0) + 1) / m0 ^ 2, le_max_right _ _, ?_, fun ξ Z γ hγ => ?_⟩
  · have : MeasureTheory.IsFiniteMeasureOnCompacts (U.muXi k p 0 ρ σ) := fmoc_Xi σ
    have : BorelSpace ((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ)) := Prod.borelSpace
    have : BorelSpace ((U.LW σ → ℂ) × (G.UT p → ℂ)) := Prod.borelSpace
    have : BorelSpace (U.XiH p 0 σ) := Prod.borelSpace
    have : BorelSpace (U.RC k p ρ × U.RC k p ρ) := Prod.borelSpace
    have : BorelSpace (U.Xi k p 0 ρ σ) := Prod.borelSpace
    refine Integrable.const_mul ?_ _
    exact (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator measurableSet_closedBall
  have hZ1 : G.detM Z = 1 := detM_zero Z
  by_cases h0 : H (U.gaXi k ρ σ d ξ Z γ) = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      (bumpG_nonneg _ _)
  have hG := Formalism.FourierDecayAlt.P.Ux10.gaXi_mem Formalism.FourierDecayAlt.P.slice_membership Formalism.FourierDecayAlt.P.radical_parametrisation σ d hd ξ Z
    (by rw [hZ1]; exact one_ne_zero) hγ
  have hgR := hR _ hG h0
  have hgN0 : 0 ≤ B.gN (U.gaXi k ρ σ d ξ Z γ) := Real.sqrt_nonneg _
  have hgR0 : B.gN (U.gaXi k ρ σ d ξ Z γ) ≤ R0 := hgR.trans (le_max_left _ _)
  have hD : U.DjU k (p + 0) ρ (U.gaXi k ρ σ d ξ Z γ) = δ0 := by
    rw [Formalism.FourierDecayAlt.P.Ux10.DjU_gaXi Formalism.FourierDecayAlt.P.hat_z_on_slice, hZ1, mul_one]
  have hMb : ‖H (U.gaXi k ρ σ d ξ Z γ)‖ ≤ max M 0 := (hM _ ⟨⟨hG, hgR⟩, hD⟩).trans (le_max_left _ _)

  have hdetZ : (U.ZjH σ d ξ.2 Z).det ≠ 0 := by
    rw [Formalism.FourierDecayAlt.P.level_determinant_z, hZ1, mul_one]; exact hδ0ne
  have hdetZ' : ‖(U.ZjH σ d ξ.2 Z).det‖ = ‖δ0‖ := by
    rw [Formalism.FourierDecayAlt.P.level_determinant_z, hZ1, mul_one]
  obtain ⟨b1, b2, b3, -, b5⟩ := hC1 ξ.1.1 ξ.1.2 (U.ZjH σ d ξ.2 Z) γ hdetZ hγ
  have hgaXi : U.gaXi k ρ σ d ξ Z γ =
      (U.Rn k (p + 0) ρ ξ.1.1)⁻¹ * U.mMap k (p + 0) ρ (U.ZjH σ d ξ.2 Z) γ * U.Rn k (p + 0) ρ ξ.1.2 := rfl
  rw [← hgaXi, hdetZ', ← hm0] at b1 b2 b5
  rw [← hgaXi] at b3
  have hpow : ∀ n : ℕ, B.gN (U.gaXi k ρ σ d ξ Z γ) ^ n ≤ R0 ^ n := fun n => pow_le_pow_left₀ hgN0 hgR0 n
  have bx1 : ‖ξ.1.1‖ ≤ B1 := by
    refine (Formalism.FourierDecayAlt.P.Ux6.norm_le_gN_Rn ξ.1.1).trans (b1.trans ?_)
    rw [hB1]
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _) (hpow _) (pow_nonneg hgN0 _) hc1n) hm0pos.le
  have bx2 : ‖ξ.1.2‖ ≤ B1 := by
    refine (Formalism.FourierDecayAlt.P.Ux6.norm_le_gN_Rn ξ.1.2).trans (b2.trans ?_)
    rw [hB1]
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _) (hpow _) (pow_nonneg hgN0 _) hc1n) hm0pos.le
  have hmx : U.mx (U.ZjH σ d ξ.2 Z) ≤ c1 * R0 :=
    b3.trans (mul_le_mul (le_max_left _ _) hgR0 hgN0 hc1n)
  have hmx0 : 0 ≤ U.mx (U.ZjH σ d ξ.2 Z) := norm_nonneg _
  obtain ⟨e1, e2, e3, e4, -⟩ := hC2 ξ.2 Z
  have hη : ∀ t : ℝ, t ≤ C2 * U.mx (U.ZjH σ d ξ.2 Z) ^ p → t ≤ B2 := fun t ht =>
    ht.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hmx0 hmx p) (pow_nonneg hmx0 _) hc2n)
  have hξ : ‖ξ‖ ≤ max B1 B2 := by
    rw [norm_prod_le_iff]
    refine ⟨?_, ?_⟩
    · rw [norm_prod_le_iff]
      exact ⟨bx1.trans (le_max_left _ _), bx2.trans (le_max_left _ _)⟩
    · rw [norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨⟨(hη _ e1).trans (le_max_right _ _), (hη _ e2).trans (le_max_right _ _)⟩,
        ⟨(hη _ e3).trans (le_max_right _ _), (hη _ e4).trans (le_max_right _ _)⟩⟩
  have hind : (Metric.closedBall (0 : U.Xi k p 0 ρ σ) (max B1 B2)).indicator (fun _ => (1 : ℝ)) ξ = 1 := by
    rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hξ)]
  have hbump : bumpG (c1 * R0 ^ (2 * (p + 0) + 1) / m0 ^ 2) γ = 1 := by
    apply bumpG_eq_one
    refine b5.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _) (hpow _) (pow_nonneg hgN0 _) hc1n)
      (pow_nonneg hm0pos.le _)
  rw [hind, hbump, mul_one, mul_one]
  exact hMb
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
