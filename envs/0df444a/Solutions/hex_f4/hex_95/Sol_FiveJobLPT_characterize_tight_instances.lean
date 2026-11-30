-- Prove2me | solution 1 for FiveJobLPT.characterize_tight_instances
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T16:53:07.814221+00:00
-- url     : https://prove2.me/submissions/6f03cb59-17c3-47aa-88fc-825f367d3fdb

import Mathlib.Tactic.Linarith
import Definitions.hex_2d.hex_d5.Def_T69P03FiveJobLPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace FiveJobLPT

/-- On the proposed scaled instance, the specified tie-breaking LPT run has
makespan `7t`. -/
theorem scaledTight_greedyMakespan (w : Jobs) (t : ℝ) (ht : 0 < t)
    (h0 : w 0 = 3 * t)
    (h1 : w 1 = 3 * t)
    (h2 : w 2 = 2 * t)
    (h3 : w 3 = 2 * t)
    (h4 : w 4 = 2 * t) :
    greedyMakespan w = 7 * t := by
  have h20 : ¬ (2 * t ≤ 0) := by nlinarith
  have h30 : ¬ (3 * t ≤ 0) := by nlinarith
  have hbranch : ¬ (3 * t + 2 * t ≤ 3 * t) := by nlinarith
  simp [greedyMakespan, greedyLoad, greedyStep, h0, h1, h2, h3, h4,
    ht.le, h20, h30, hbranch]
  nlinarith

private theorem total_le_twice_makespan (w : Jobs) (slot : Fin 5 → Bool) :
    w 0 + w 1 + w 2 + w 3 + w 4 ≤ 2 * scheduleMakespan w slot := by
  have hsum :
      (∑ i : Fin 5, if slot i then w i else 0) +
        (∑ i : Fin 5, if slot i then 0 else w i) = ∑ i : Fin 5, w i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : slot i <;> simp [h]
  have htotal : (∑ i : Fin 5, w i) = w 0 + w 1 + w 2 + w 3 + w 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + 0)))) = _
    ring
  unfold scheduleMakespan
  linarith [le_max_left
      (∑ i : Fin 5, if slot i then w i else 0)
      (∑ i : Fin 5, if slot i then 0 else w i),
    le_max_right
      (∑ i : Fin 5, if slot i then w i else 0)
      (∑ i : Fin 5, if slot i then 0 else w i)]

private theorem scaledTight_optimal (w : Jobs) (opt : ℝ) (hopt : IsOptimal w opt)
    (t : ℝ) (ht : 0 < t)
    (h0 : w 0 = 3 * t) (h1 : w 1 = 3 * t)
    (h2 : w 2 = 2 * t) (h3 : w 3 = 2 * t) (h4 : w 4 = 2 * t) :
    opt = 6 * t := by
  rcases hopt with ⟨⟨slot, hslot⟩, hopt⟩
  have hlower := total_le_twice_makespan w slot
  rw [hslot, h0, h1, h2, h3, h4] at hlower
  have hupper := hopt (fun i => decide (i.val < 2))
  simp [scheduleMakespan, Fin.sum_univ_succ, h0, h1, h2, h3, h4] at hupper
  rcases hupper with hupper | hupper <;> linarith

set_option maxHeartbeats 20000000 in
private theorem equality_implies_scaled (w : Jobs) (hw : PositiveAndSorted w)
    (opt : ℝ) (hopt : IsOptimal w opt)
    (heq : 6 * greedyMakespan w = 7 * opt) : ScaledTightInstance w := by
  rcases hw with ⟨hpos, hsorted⟩
  rcases hopt with ⟨⟨slot, hslot⟩, _⟩
  have hp0 := hpos 0
  have hp4 := hpos 4
  have hs01 := hsorted 0 1 (by decide)
  have hs12 := hsorted 1 2 (by decide)
  have hs23 := hsorted 2 3 (by decide)
  have hs34 := hsorted 3 4 (by decide)
  have ha := le_max_left
    (∑ i : Fin 5, if slot i then w i else 0)
    (∑ i : Fin 5, if slot i then 0 else w i)
  have hb := le_max_right
    (∑ i : Fin 5, if slot i then w i else 0)
    (∑ i : Fin 5, if slot i then 0 else w i)
  change _ ≤ scheduleMakespan w slot at ha hb
  rw [hslot] at ha hb
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at ha hb
  change (if slot 0 then w 0 else 0) +
    ((if slot 1 then w 1 else 0) + ((if slot 2 then w 2 else 0) +
      ((if slot 3 then w 3 else 0) + ((if slot 4 then w 4 else 0) + 0)))) ≤ opt at ha
  change (if slot 0 then 0 else w 0) +
    ((if slot 1 then 0 else w 1) + ((if slot 2 then 0 else w 2) +
      ((if slot 3 then 0 else w 3) + ((if slot 4 then 0 else w 4) + 0)))) ≤ opt at hb
  have htotal := total_le_twice_makespan w slot
  rw [hslot] at htotal
  simp [greedyMakespan, greedyLoad, greedyStep, not_le_of_gt hp0, hs01] at heq
  simp only [max_def] at heq
  have htight :
      w 0 = 3 * (w 4 / 2) ∧ w 1 = 3 * (w 4 / 2) ∧
      w 2 = 2 * (w 4 / 2) ∧ w 3 = 2 * (w 4 / 2) := by
    split_ifs at heq <;> try linarith
    all_goals
      split_ifs at ha hb <;> try linarith
    all_goals
      constructor <;> try linarith
      constructor <;> try linarith
      constructor <;> linarith
  exact ⟨w 4 / 2, by linarith, htight.1, htight.2.1,
    htight.2.2.1, htight.2.2.2, by ring⟩

end FiveJobLPT

theorem solution (w : FiveJobLPT.Jobs) (hw : FiveJobLPT.PositiveAndSorted w)
    (opt : ℝ) (hopt : FiveJobLPT.IsOptimal w opt) :
    6 * FiveJobLPT.greedyMakespan w = 7 * opt ↔
      FiveJobLPT.ScaledTightInstance w := by
  constructor
  · exact FiveJobLPT.equality_implies_scaled w hw opt hopt
  · rintro ⟨t, ht, h0, h1, h2, h3, h4⟩
    have hg := FiveJobLPT.scaledTight_greedyMakespan w t ht h0 h1 h2 h3 h4
    have ho := FiveJobLPT.scaledTight_optimal w opt hopt t ht h0 h1 h2 h3 h4
    rw [hg, ho]
    ring
