-- Prove2me | solution 1 for DynPrincipalAgent.HJB.eq_9_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:59:42.212634+00:00
-- url     : https://prove2.me/submissions/25f2cabe-e8be-456f-89c2-b1da774a89fe

import Theorems.hex_7b.hex_05.Thm_DynPrincipalAgent_HJB_theorem_7_1_monotone

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP
open DynPrincipalAgent.HJB

theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω]
    (S : Setting Ω) (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} - M.cP t ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.Lund θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
  have htT : (t : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg t, by exact_mod_cast ht.le⟩
  have hR := (h31.a27.R_bounds θ t htT).2
  have hc : 0 ≤ M.c θ t :=
    le_trans (le_of_lt (div_pos one_pos (lt_of_lt_of_le one_pos hM.Λ₀_ge_one))) (h31.c_ge θ t htT)
  have hLR : M.Lund θ t ≤ M.R θ t := by unfold Model.Lund; linarith
  have hmono := theorem_7_1_monotone M θ hM S hIh t ht (M.Lund θ t) (M.R θ t) hLR hR
  have hcP := h31.cP_nonneg t htT
  linarith

