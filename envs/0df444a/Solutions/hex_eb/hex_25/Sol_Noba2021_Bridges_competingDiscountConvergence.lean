-- Prove2me | solution 1 for Noba2021.Bridges.competingDiscountConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:15:26.767476+00:00
-- url     : https://prove2.me/submissions/9d082004-f372-441b-a86b-f190a0806ecb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {ι : Type} (l : Filter ι) (q : ℝ) (hq : 0 < q)
    (A B : ι → ℝ≥0∞) (a b : ℝ≥0∞)
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (ht : a = b → a = ⊤) :
    Tendsto (fun n => if A n < B n then disc q (A n) else 0) l
      (𝓝 (if a < b then disc q a else 0)) := by
  let d (u : ℝ≥0∞) := disc q u
  have hc := Noba2021.Bridges.discountContinuous q hq
  have hd : Tendsto (fun n => d (A n)) l (𝓝 (d a)) := hc.continuousAt.tendsto.comp hA
  rcases lt_trichotomy a b with hl | he | hg
  · rw [if_pos hl]
    refine hd.congr' ?_
    exact ((hA.eventually_lt hB hl)).mono (fun n hn => (if_pos hn).symm)
  · have htop : a = ⊤ := ht he
    have dtop : d a = 0 := by rw [htop]; rfl
    rw [dtop] at hd
    rw [if_neg he.not_lt]
    have hn (n : ι) : 0 ≤ (if A n < B n then d (A n) else 0) ∧
        (if A n < B n then d (A n) else 0) ≤ d (A n) := by
      have hh := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 (A n)
      split_ifs
      · exact ⟨hh.1,le_rfl⟩
      · exact ⟨le_rfl,hh.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => (hn n).1) (fun n => (hn n).2)
  · rw [if_neg hg.not_gt]
    refine tendsto_const_nhds.congr' ?_
    exact ((hB.eventually_lt hA hg)).mono (fun n hn => (if_neg hn.not_gt).symm)
