-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.slice_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:12:05.256237+00:00
-- url     : https://prove2.me/submissions/adff6396-e8b7-4ead-93f8-f4603c8f2938

import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Theorems.hex_f1.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_det_ne
import Theorems.hex_c4.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBM_zjH_det
import Theorems.hex_c9.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBM_gaXi_mem_GV
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_3d.hex_60.Thm_Formalism_FourierDecayAlt_P_PBE_isCompact_gN_le
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_24.hex_c1.Thm_Formalism_FourierDecayAlt_P_Ux6_norm_le_gN_Rn
import Theorems.hex_64.hex_99.Thm_Formalism_FourierDecayAlt_P_aux_statement_17
import Theorems.hex_ff.hex_3b.Thm_Formalism_FourierDecayAlt_P_block3_apply_embedding
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (k r : ℕ) (hr : 1 ≤ r) (σ : Equiv.Perm (Fin r)) (d : Fin r → ℂ) (hd : ∀ i, d i ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : B.Mat k r → E)
    (hFc : ContinuousOn F (B.GV k r)) (R : ℝ) (hFs : ∀ g ∈ B.GV k r, F g ≠ 0 → B.gN g ≤ R) :
    ∃ (M : ℝ) (Bs : Set (U.Xi k r 0 0 σ)), MeasurableSet Bs ∧ U.muXi k r 0 0 σ Bs < ⊤ ∧
      ∀ (ξ : U.Xi k r 0 0 σ) (γ : B.Mat k 0), γ ∈ B.GV k 0 →
        ‖F (U.gaXi k 0 σ d ξ (fun a => a.elim0) γ)‖ ≤ Bs.indicator (fun _ => M) ξ := by

  have hK : IsCompact {g : B.Mat k r | g ∈ B.GV k r ∧ B.gN g ≤ R} := by
    have h1 := Formalism.FourierDecayAlt.P.PBE.isCompact_gN_le k r R
    have h2 := (Formalism.FourierDecayAlt.P.unitary_group_closed k r).closed
    have : {g : B.Mat k r | g ∈ B.GV k r ∧ B.gN g ≤ R} = B.GV k r ∩ {g | B.gN g ≤ R} := rfl
    rw [this]; exact h1.inter_left h2
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hFc.mono fun g hg => hg.1)

  obtain ⟨C1, hC1⟩ := Formalism.FourierDecayAlt.P.block3_apply_embedding k r 0 hr
  obtain ⟨C2, hC2⟩ := Formalism.FourierDecayAlt.P.aux_statement_17 r 0 σ d hd
  set δ := ‖(U.hMat σ d).det‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (hMat_det_ne σ d hd)
  set R0 := max R 0
  set C1' := max C1 0
  set C2' := max C2 0
  set K1 := C1' * R0 ^ r / min 1 δ
  set K2 := C2' * (C1' * R0) ^ r
  set K := max (max K1 K2) 0
  set B1 : Set (U.RC k (r + 0) 0) := Metric.closedBall (0 : Fin (2 * 0 + k + 1) → Fin (r + 0) → ℂ) K ×ˢ
    (Metric.closedBall (0 : G.UT (r + 0) → ℂ) K ×ˢ Metric.closedBall (0 : Fin (r + 0) → ℝ) K) with hB1
  set Bs : Set (U.Xi k r 0 0 σ) :=
    (B1 ×ˢ B1) ×ˢ
      ((Metric.closedBall (0 : Fin 0 → Fin r → ℂ) K ×ˢ Metric.closedBall (0 : Fin r → Fin 0 → ℂ) K) ×ˢ
        (Metric.closedBall (0 : U.LW σ → ℂ) K ×ˢ Metric.closedBall (0 : G.UT r → ℂ) K)) with hBs
  have hB1m : MeasurableSet B1 := Metric.isClosed_closedBall.measurableSet.prod
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
  have hprod : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
      {s : Set α} {t : Set β}, μ s < ⊤ → ν t < ⊤ → (μ.prod ν) (s ×ˢ t) < ⊤ := by
    intro α β _ _ μ ν _ s t hs ht; rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hs ht
  have hRC : U.muRC k (r + 0) 0 B1 < ⊤ := by
    unfold U.muRC
    exact hprod volume volume measure_closedBall_lt_top (hprod volume volume measure_closedBall_lt_top
      measure_closedBall_lt_top)
  refine ⟨max M0 0, Bs, ?_, ?_, ?_⟩
  · exact (hB1m.prod hB1m).prod
      ((Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet).prod
        (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet))
  · unfold U.muXi U.muXiH
    have h1 : SFinite (volume : Measure ((G.UT (r + 0) → ℂ) × (Fin (r + 0) → ℝ))) :=
      (inferInstance : SFinite ((volume : Measure (G.UT (r + 0) → ℂ)).prod (volume : Measure (Fin (r + 0) → ℝ))))
    have : SFinite (U.muRC k (r + 0) 0) :=
      (inferInstance : SFinite ((volume : Measure (Fin (2 * 0 + k + 1) → Fin (r + 0) → ℂ)).prod
        (volume : Measure ((G.UT (r + 0) → ℂ) × (Fin (r + 0) → ℝ)))))
    exact hprod _ volume (hprod _ _ hRC hRC)
      (hprod volume volume (hprod volume volume measure_closedBall_lt_top measure_closedBall_lt_top)
        (hprod volume volume measure_closedBall_lt_top measure_closedBall_lt_top))
  · intro ξ γ hγ
    set g := U.gaXi k 0 σ d ξ (fun a => a.elim0) γ with hg
    by_cases hF : F g = 0
    · rw [hF, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) ξ
    · have hgG : g ∈ B.GV k r := gaXi_mem_GV σ d hd ξ γ hγ
      have hgR := hFs g hgG hF
      have hgn : 0 ≤ B.gN g := Real.sqrt_nonneg _
      have hgR0 : B.gN g ≤ R0 := hgR.trans (le_max_left _ _)
      have hdet : (U.ZjH σ d ξ.2 (fun a => a.elim0)).det ≠ 0 := by rw [zjH_det]; exact hMat_det_ne σ d hd
      obtain ⟨h1, h2, h3, -, -⟩ := hC1 ξ.1.1 ξ.1.2 (U.ZjH σ d ξ.2 (fun a => a.elim0)) γ hdet hγ
      have hdetn : ‖(U.ZjH σ d ξ.2 (fun a => a.elim0)).det‖ = δ := by rw [zjH_det]
      rw [hdetn] at h1 h2
      have hmin : 0 < min 1 δ := lt_min one_pos hδ0
      have hC1n : 0 ≤ C1' := le_max_right _ _
      have hpow : B.gN g ^ r ≤ R0 ^ r := pow_le_pow_left₀ hgn hgR0 r
      have hpow0 : 0 ≤ B.gN g ^ r := pow_nonneg hgn r
      have hb1 : ‖ξ.1.1‖ ≤ K1 := by
        refine (Formalism.FourierDecayAlt.P.Ux6.norm_le_gN_Rn ξ.1.1).trans (h1.trans ?_)
        refine div_le_div_of_nonneg_right ?_ hmin.le
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans (mul_le_mul_of_nonneg_left hpow hC1n)
      have hb2 : ‖ξ.1.2‖ ≤ K1 := by
        refine (Formalism.FourierDecayAlt.P.Ux6.norm_le_gN_Rn ξ.1.2).trans (h2.trans ?_)
        refine div_le_div_of_nonneg_right ?_ hmin.le
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0).trans (mul_le_mul_of_nonneg_left hpow hC1n)
      have hmx : U.mx (U.ZjH σ d ξ.2 (fun a => a.elim0)) ≤ C1' * R0 :=
        h3.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hgn).trans (mul_le_mul_of_nonneg_left hgR0 hC1n))
      have hmx0 : 0 ≤ U.mx (U.ZjH σ d ξ.2 (fun a => a.elim0)) := norm_nonneg _
      obtain ⟨e1, e2, e3, e4, -, -⟩ := hC2 ξ.2 (fun a => a.elim0)
      have hC2n : 0 ≤ C2' := le_max_right _ _
      have hpm : U.mx (U.ZjH σ d ξ.2 (fun a => a.elim0)) ^ r ≤ (C1' * R0) ^ r := pow_le_pow_left₀ hmx0 hmx r
      have hpm0 : 0 ≤ U.mx (U.ZjH σ d ξ.2 (fun a => a.elim0)) ^ r := pow_nonneg hmx0 r
      have hK2 : ∀ t : ℝ, t ≤ C2 * U.mx (U.ZjH σ d ξ.2 (fun a => a.elim0)) ^ r → t ≤ K2 := fun t ht =>
        ht.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpm0).trans (mul_le_mul_of_nonneg_left hpm hC2n))
      have hξ : ‖ξ‖ ≤ K := by
        have k1 : K1 ≤ K := le_max_left _ _ |>.trans (le_max_left _ _)
        have k2 : K2 ≤ K := le_max_right _ _ |>.trans (le_max_left _ _)
        exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hb1.trans k1, hb2.trans k1⟩,
          norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(hK2 _ e1).trans k2, (hK2 _ e2).trans k2⟩,
            norm_prod_le_iff.2 ⟨(hK2 _ e3).trans k2, (hK2 _ e4).trans k2⟩⟩⟩
      have hmem : ξ ∈ Bs := by
        have hb := fun {α : Type} [SeminormedAddCommGroup α] (x : α) (h : ‖x‖ ≤ K) =>
          (show x ∈ Metric.closedBall (0 : α) K by rw [Metric.mem_closedBall, dist_zero_right]; exact h)
        obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩, h23, h24⟩ :
            (‖ξ.1.1‖ ≤ K ∧ ‖ξ.1.2‖ ≤ K) ∧ (‖ξ.2.1.1‖ ≤ K ∧ ‖ξ.2.1.2‖ ≤ K) ∧ ‖ξ.2.2.1‖ ≤ K ∧ ‖ξ.2.2.2‖ ≤ K := by
          obtain ⟨ha, hb'⟩ := norm_prod_le_iff.1 hξ
          obtain ⟨ha1, ha2⟩ := norm_prod_le_iff.1 ha
          obtain ⟨hb1', hb2'⟩ := norm_prod_le_iff.1 hb'
          exact ⟨⟨ha1, ha2⟩, norm_prod_le_iff.1 hb1', norm_prod_le_iff.1 hb2'⟩
        have hrc : ∀ x : U.RC k (r + 0) 0, ‖x‖ ≤ K → x ∈ B1 := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := norm_prod_le_iff.1 hx
          obtain ⟨hx21, hx22⟩ := norm_prod_le_iff.1 hx2
          exact ⟨hb _ hx1, hb _ hx21, hb _ hx22⟩
        exact ⟨⟨hrc _ h11, hrc _ h12⟩, ⟨hb _ h21, hb _ h22⟩, hb _ h23, hb _ h24⟩
      rw [Set.indicator_of_mem hmem]
      exact (hM0 g ⟨hgG, hgR⟩).trans (le_max_left _ _)
end Formalism.FourierDecayAlt.P.PBM
