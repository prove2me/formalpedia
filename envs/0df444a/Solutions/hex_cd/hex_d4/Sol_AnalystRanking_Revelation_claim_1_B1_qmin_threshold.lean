-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_1_B1_qmin_threshold
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:25.942327+00:00
-- url     : https://prove2.me/submissions/94cccdc8-7b74-49e4-9266-fe8ff066bcd0

import Mathlib
import Definitions.hex_bf.hex_2f.Def_AnalystRanking_Revelation_dUh
import Definitions.hex_b9.hex_2f.Def_AnalystRanking_Revelation_dUl
import Definitions.hex_d5.hex_2f.Def_AnalystRanking_Revelation_qminCheck
import Definitions.hex_79.hex_16.Def_AnalystRanking_Revelation_phiConvexity

open AnalystRanking.Revelation

theorem solution (γ ρ q w1 w0 w2 : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw20 : w2 < w0) (hw01 : w0 < w1) (hρ : 0 < ρ) :
    0 < qminCheck γ ρ (phiConvexity w1 w0 w2) ∧ qminCheck γ ρ (phiConvexity w1 w0 w2) < 1 ∧
      (0 ≤ dUh w1 w0 w2 q γ ρ (1, 1) ↔ 1 - qminCheck γ ρ (phiConvexity w1 w0 w2) ≤ q) ∧
      (0 ≤ dUl w1 w0 w2 q γ ρ (1, 1) ↔ q ≤ qminCheck γ ρ (phiConvexity w1 w0 w2)) := by
  let a := w1 - w0
  let b := w0 - w2
  let φ := phiConvexity w1 w0 w2
  let D := (1 - γ) * a + γ * b
  have ha : 0 < a := sub_pos.mpr hw01
  have hb : 0 < b := sub_pos.mpr hw20
  have hγ : 0 < γ := by linarith only [hγ1]
  have hγ' : 0 < 1 - γ := sub_pos.mpr hγ2
  have hρ' : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hD : 0 < D := add_pos (mul_pos hγ' ha) (mul_pos hγ hb)
  -- Clear the convexity ratio using the original payoff increments.
  have hφ : φ * b = a := div_mul_cancel₀ a hb.ne'
  have hden : 0 < (1 - γ) * φ + γ :=
    add_pos (mul_pos hγ' (div_pos ha hb)) hγ
  have hratio : D * ((φ - 1) / ((1 - γ) * φ + γ)) = a - b := by
    have hscale : D = b * ((1 - γ) * φ + γ) := by
      dsimp [D]
      rw [← hφ]
      ring
    rw [hscale, mul_assoc, mul_div_cancel₀ _ hden.ne', mul_sub, mul_one, mul_comm b φ, hφ]
  have hcut : D * qminCheck γ ρ φ = γ * D - ρ * γ * (1 - γ) * (a - b) := by
    rw [qminCheck, mul_sub, mul_left_comm D (ρ * γ * (1 - γ)), hratio, mul_comm D γ]
  have hm (s : Bool) : 0 < sigProbMarg q γ s := by
    have hq' : 0 < 1 - q := sub_pos.mpr hq1
    cases s <;> simp [sigProbMarg, prior, sigMarg] <;> positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_pos_iff_of_pos_left hD, hcut]
    calc
      0 < (γ ^ 2 + ρ * γ * (1 - γ)) * b + (1 - ρ) * γ * (1 - γ) * a := by
        have hχ := mul_nonneg (mul_nonneg hρ0 hγ.le) hγ'.le
        exact add_pos_of_pos_of_nonneg
          (mul_pos (add_pos_of_pos_of_nonneg (pow_pos hγ 2) hχ) hb) (by positivity)
      _ = γ * D - ρ * γ * (1 - γ) * (a - b) := by dsimp [D]; ring
  · rw [← sub_pos, ← mul_pos_iff_of_pos_left hD, mul_sub, mul_one, hcut]
    calc
      0 < ((1 - γ) ^ 2 + ρ * γ * (1 - γ)) * a + (1 - ρ) * γ * (1 - γ) * b := by
        positivity
      _ = D - (γ * D - ρ * γ * (1 - γ) * (a - b)) := by dsimp [D]; ring
  · have hh : dUh w1 w0 w2 q γ ρ (1, 1) =
        D * (q - (1 - qminCheck γ ρ φ)) / sigProbMarg q γ true := by
      unfold dUh interimPay
      rw [← sub_div, mul_sub D, mul_sub D, hcut]
      congr 1
      simp [prior, sigProb, sigMarg, fprob, rankPay, D, a, b]
      ring
    rw [hh, le_div_iff₀ (hm true), zero_mul, mul_nonneg_iff_of_pos_left hD, sub_nonneg]
  · have hl : dUl w1 w0 w2 q γ ρ (1, 1) =
        D * (qminCheck γ ρ φ - q) / sigProbMarg q γ false := by
      unfold dUl interimPay
      rw [← sub_div, mul_sub D, hcut]
      congr 1
      simp [prior, sigProb, sigMarg, fprob, rankPay, D, a, b]
      ring
    rw [hl, le_div_iff₀ (hm false), zero_mul, mul_nonneg_iff_of_pos_left hD, sub_nonneg]
