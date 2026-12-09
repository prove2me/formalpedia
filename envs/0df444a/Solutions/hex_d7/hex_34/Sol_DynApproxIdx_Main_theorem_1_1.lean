-- Prove2me | solution 1 for DynApproxIdx.Main.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T11:53:53.960793+00:00
-- url     : https://prove2.me/submissions/b613dc0e-d7cc-4a43-bc26-8a3d1fdbdd85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_eb.Thm_DynApproxIdx_Main_restricted_index_exists
import Theorems.hex_ae.hex_f7.Thm_DynApproxIdx_Main_two_phase_rebuilding

open DynApproxIdx.Main MeasureTheory

private theorem size_le_phase_cube {n s : ℕ} (hs : 2 ≤ s) (hcomp : 4 * n ≤ 9 * s) :
    n ≤ s ^ 3 := by
  have hsq := Nat.mul_le_mul hs hs
  have hprod := Nat.mul_le_mul_right s hsq
  have hlin : n ≤ 3 * s := by omega
  nlinarith

private theorem phase_tail {n s : ℕ} {a : ℝ} (hn : 2 ≤ n) (hs : n ≤ s ^ 3) (ha : 0 < a) :
    (s : ℝ) ^ (-(3 * (a + 1))) ≤ (n : ℝ) ^ (-a) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hns : (n : ℝ) ≤ (s : ℝ) ^ 3 := by exact_mod_cast hs
  calc
    (s : ℝ) ^ (-(3 * (a + 1))) = ((s : ℝ) ^ 3) ^ (-a - 1) := by
      rw [← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    _ ≤ (n : ℝ) ^ (-a - 1) := Real.rpow_le_rpow_of_nonpos hn' hns (by linarith)
    _ = _ := Real.rpow_sub_one hn'.ne' _

theorem solution :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
        ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w : ℕ, cw * widthReq k σ ≤ w →
          (∀ j : ℕ, j ≤ σ.length →
            DynBrooks.coinMeasure w {ω | ¬ OpWithin c e C P ω k σ j}
              ≤ ENNReal.ofReal ((nAt k σ j : ℝ) ^ (-a))) ∧
          ∀ ω : ℕ → BitVec w, QueriesCorrect P ω k σ := by
  obtain ⟨c₀, hc₀, e₀, hfixed⟩ := restricted_index_exists
  obtain ⟨c, hc, e, hrebuild⟩ := two_phase_rebuilding c₀ e₀ hc₀ hfixed
  refine ⟨c, hc, e, ?_⟩
  intro a ha
  obtain ⟨P, C, cw, hP⟩ := hrebuild (3 * (a + 1)) (by positivity)
  refine ⟨P, C, cw, ?_⟩
  intro k hk σ hσ w hw
  obtain ⟨hcorrect, hphases⟩ := hP k hk σ hσ w hw
  refine ⟨?_, hcorrect⟩
  intro j hj
  obtain ⟨s, t, A, B, hs, ht, hbad, hA, hB⟩ := hphases j hj
  have hk' : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hn : 2 ≤ nAt k σ j := by
    cases j with
    | zero => exact hk'
    | succ i => exact hk'.trans (le_max_right _ _)
  have hscube := size_le_phase_cube (hk'.trans hs.1) hs.2.1
  have htcube := size_le_phase_cube (hk'.trans ht.1) ht.2.1
  let n : ℝ := nAt k σ j
  have hn' : (2 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hn
  have hnpos : 0 < n := by linarith
  have htail : 0 ≤ n ^ (-a) := Real.rpow_nonneg hnpos.le _
  have hsum : n ^ (-a) / n + n ^ (-a) / n ≤ n ^ (-a) := by
    rw [← add_div, div_le_iff₀ hnpos]
    nlinarith [mul_le_mul_of_nonneg_left hn' htail]
  calc
    _ ≤ DynBrooks.coinMeasure w (A ∪ B) := measure_mono hbad
    _ ≤ DynBrooks.coinMeasure w A + DynBrooks.coinMeasure w B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (n ^ (-a) / n) + ENNReal.ofReal (n ^ (-a) / n) :=
      add_le_add (hA.trans (ENNReal.ofReal_le_ofReal (phase_tail hn hscube ha)))
        (hB.trans (ENNReal.ofReal_le_ofReal (phase_tail hn htcube ha)))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (div_nonneg htail hnpos.le) (div_nonneg htail hnpos.le)]
      exact ENNReal.ofReal_le_ofReal hsum
