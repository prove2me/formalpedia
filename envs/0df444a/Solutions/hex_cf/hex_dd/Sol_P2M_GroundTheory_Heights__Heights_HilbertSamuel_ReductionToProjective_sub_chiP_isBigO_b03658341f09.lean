-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_sub_chiP_isBigO_b03658341f09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:26.881548+00:00
-- url     : https://prove2.me/submissions/43a75908-4cd0-4345-9fc1-38cd07f05dc2

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
import Definitions.hex_a6.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionToProjective
import Theorems.hex_7d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_powLog_shift_le_f73f8f8da611
import Theorems.hex_10.hex_a5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_add_sub_le
import Theorems.hex_13.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_chiP_succ_sub_le
import Theorems.hex_ab.hex_9f.Thm_ReciprocityTheory_GeometryOfNumbersTheory_powLog_mono
import Theorems.hex_15.hex_af.Thm_ReciprocityTheory_GeometryOfNumbersTheory_powLog_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
theorem _root_.solution (D k : ℕ) (δ C : ℝ) (hδ : 0 ≤ δ) (chi : ℕ → ℝ)
    (hlo : ∀ n : ℕ, k + 1 ≤ n → δ * chiP D (n - k) - C * (n : ℝ) ^ D * Real.log (n + 1) ≤ chi n)
    (hhi : ∀ n : ℕ, k + 1 ≤ n → chi n ≤ δ * chiP D (n + k) + C * (n : ℝ) ^ D * Real.log (n + 1)) :
    (fun n => chi n - δ * chiP D n) =O[atTop] fun n : ℕ => (n : ℝ) ^ D * Real.log ((n : ℝ) + 1) := by
  obtain ⟨C', hC'⟩ := exists_chiP_succ_sub_le D
  refine IsBigO.of_bound (δ * (k * (|C'| * 2 ^ (D + 1))) + |C|) ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hP0 : 0 ≤ (n : ℝ) ^ D * Real.log ((n : ℝ) + 1) := powLog_nonneg D n
  have hCP : C * (n : ℝ) ^ D * Real.log (n + 1) ≤ |C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hP0
  have hCP' : -(|C| * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))) ≤ C * (n : ℝ) ^ D * Real.log (n + 1) := by
    rw [mul_assoc, ← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le C) hP0
  have h2 : (1 : ℝ) ≤ 2 ^ (D + 1) := one_le_pow₀ (by norm_num)

  have hup : chiP D (n + k) - chiP D n ≤ k * (|C'| * 2 ^ (D + 1)) * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by
    refine (chiP_add_sub_le D C' hC' k n (by omega)).trans ?_
    calc ∑ j ∈ Finset.range k, |C'| * (((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1))
        ≤ ∑ j ∈ Finset.range k, |C'| * (2 ^ (D + 1) * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg C')
          exact powLog_shift_le D (by have := Finset.mem_range.1 hj; omega)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

  have hdn : chiP D n - chiP D (n - k) ≤ k * (|C'| * 2 ^ (D + 1)) * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by
    have h := chiP_add_sub_le D C' hC' k (n - k) (by omega)
    rw [Nat.sub_add_cancel (by omega : k ≤ n)] at h
    refine h.trans ?_
    calc ∑ j ∈ Finset.range k, |C'| * (((n - k + j : ℕ) : ℝ) ^ D * Real.log (((n - k + j : ℕ) : ℝ) + 1))
        ≤ ∑ j ∈ Finset.range k, |C'| * (2 ^ (D + 1) * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg C')
          have hj' := Finset.mem_range.1 hj
          refine (powLog_mono D (show n - k + j ≤ n by omega)).trans ?_
          exact le_mul_of_one_le_left hP0 h2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hlo' := hlo n hn
  have hhi' := hhi n hn
  have hu := mul_le_mul_of_nonneg_left hup hδ
  have hd := mul_le_mul_of_nonneg_left hdn hδ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hP0, abs_le]
  constructor
  · nlinarith
  · nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
