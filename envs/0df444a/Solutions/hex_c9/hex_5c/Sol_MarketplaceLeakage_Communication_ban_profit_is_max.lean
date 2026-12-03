-- Prove2me | solution 1 for MarketplaceLeakage.Communication.ban_profit_is_max
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:00.865005+00:00
-- url     : https://prove2.me/submissions/b746d90a-9049-4528-9602-741477fcb7a9

import Definitions.hex_e2.hex_9e.Def_MarketplaceLeakage_Communication_highPriceThreshold
import Definitions.hex_da.hex_d9.Def_MarketplaceLeakage_Communication_banProfit
import Definitions.hex_eb.hex_e2.Def_MarketplaceLeakage_Communication_banRevenue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MarketplaceLeakage.Communication

private theorem threshold_equiv {q v c η f : ℝ} (hη1 : η < 1) :
    (1 - η + η * q) * (q * v - c - f) < η * q * (v - c - f) ↔
      highPriceThreshold q v c η < f := by
  unfold highPriceThreshold
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (sub_pos.mpr hη1)]
  constructor <;> intro h <;> nlinarith only [h]

theorem solution {q v c η : ℝ} (hc : 0 < c) (hcv : c < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ((1 - η + η * q) * (q * v - c - (v - c)) < η * q * (v - c - (v - c)) ∧
        banRevenue q v c η (v - c) = piH q v c η) ∧
      (¬ ((1 - η + η * q) * (q * v - c - highPriceThreshold q v c η) <
            η * q * (v - c - highPriceThreshold q v c η)) ∧
        banRevenue q v c η (highPriceThreshold q v c η) = piL q v c η) ∧
      IsGreatest (Set.range (banRevenue q v c η)) (banProfit q v c η) := by
  have hv : 0 < v := lt_trans hc hcv
  have hA : 0 ≤ η * q := mul_nonneg hη0 hq0.le
  have hB : 0 < 1 - η + η * q := by linarith
  have hqv0 : 0 ≤ q * v := (mul_pos hq0 hv).le
  have ht : highPriceThreshold q v c η ≤ q * v - c := by
    unfold highPriceThreshold
    apply sub_le_sub_right
    apply (div_le_iff₀ (sub_pos.mpr hη1)).2
    have hcoef : 1 - (2 - q) * η ≤ 1 - η := by
      nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hq1.le)]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hqv0]
  have hqvv : q * v < v := by nlinarith [mul_pos (sub_pos.mpr hq1) hv]
  have htv : highPriceThreshold q v c η < v - c := by linarith
  have hchoiceH : (1 - η + η * q) * (q * v - c - (v - c)) <
      η * q * (v - c - (v - c)) := (threshold_equiv hη1).2 htv
  have hrevH : banRevenue q v c η (v - c) = piH q v c η := by
    unfold banRevenue
    rw [if_pos hchoiceH]
    simp only [sub_self, mul_zero, le_refl, if_true]
    dsimp [piH]
    ring
  have hchoiceL : ¬ ((1 - η + η * q) * (q * v - c - highPriceThreshold q v c η) <
      η * q * (v - c - highPriceThreshold q v c η)) := by
    rw [threshold_equiv hη1]
    exact lt_irrefl _
  have hlisting : 0 ≤ (1 - η + η * q) * (q * v - c - highPriceThreshold q v c η) :=
    mul_nonneg hB.le (sub_nonneg.mpr ht)
  have hrevL : banRevenue q v c η (highPriceThreshold q v c η) = piL q v c η := by
    simp only [banRevenue, hchoiceL, if_false, hlisting, if_true]
    dsimp [piL, highPriceThreshold]
    ring
  have hhigh : 0 ≤ piH q v c η := by
    exact mul_nonneg hA (sub_nonneg.mpr hcv.le)
  have hupper (f : ℝ) : banRevenue q v c η f ≤ banProfit q v c η := by
    unfold banRevenue banProfit
    split_ifs with hchoose hlist hlist
    · have hbound : f * (η * q) ≤ piH q v c η := by
        dsimp [piH]
        nlinarith only [hlist]
      exact le_trans hbound (le_max_left _ _)
    · exact le_trans hhigh (le_max_left _ _)
    · have hft : f ≤ highPriceThreshold q v c η := by
        apply le_of_not_gt
        intro htf
        exact hchoose ((threshold_equiv hη1).2 htf)
      have hbound : f * (1 - η + η * q) ≤ piL q v c η := by
        dsimp [piL]
        have hmul := mul_le_mul_of_nonneg_right hft hB.le
        dsimp [highPriceThreshold] at hmul
        nlinarith only [hmul]
      exact le_trans hbound (le_max_right _ _)
    · exact le_trans hhigh (le_max_left _ _)
  refine ⟨⟨hchoiceH, hrevH⟩, ⟨hchoiceL, hrevL⟩, ?_⟩
  constructor
  · unfold banProfit
    rcases le_total (piH q v c η) (piL q v c η) with h | h
    · rw [max_eq_right h]
      exact ⟨highPriceThreshold q v c η, hrevL⟩
    · rw [max_eq_left h]
      exact ⟨v - c, hrevH⟩
  · intro y hy
    rcases hy with ⟨f, rfl⟩
    exact hupper f
