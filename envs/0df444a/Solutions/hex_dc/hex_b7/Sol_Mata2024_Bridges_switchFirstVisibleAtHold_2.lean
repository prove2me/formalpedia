-- Prove2me | solution 2 for Mata2024.Bridges.switchFirstVisibleAtHold
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:34:53.175781+00:00
-- url     : https://prove2.me/submissions/e211f01e-5019-4e83-a4ed-b9d7b962b3b0

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      let T := S.hold 0 ω
      S.H T ω = S.state 1 ω ∧
        S.X T ω = S.driver (0,i) ω T+S.mark (0,i,S.state 1 ω) ω := by
  obtain ⟨-, -, -, -, -, -, hae, -, hdrv, -⟩ := hS
  filter_upwards [hae i, hdrv i] with ω hω hd
  obtain ⟨h0, hpos, -, hHX⟩ := hω
  have hseg : segmentIndex S (S.hold 0 ω) ω = 1 := by
    unfold segmentIndex
    apply IsGreatest.csSup_eq
    refine ⟨by simp [epoch], ?_⟩
    intro n hn
    simp only [Set.mem_setOf_eq] at hn
    by_contra hne
    push_neg at hne
    have h2 : epoch S 2 ω ≤ epoch S n ω := by
      unfold epoch
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    have he2 : epoch S 2 ω = S.hold 0 ω + S.hold 1 ω := by
      simp [epoch, Finset.sum_range_succ]
    have h3 : S.hold 0 ω + S.hold 1 ω ≤ S.hold 0 ω := by
      rw [← he2]
      exact h2.trans hn
    exact absurd h3 (not_le.mpr (lt_add_of_pos_right _ (hpos 1).1))
  dsimp only
  obtain ⟨hH, hX⟩ := hHX (S.hold 0 ω)
  refine ⟨?_, ?_⟩
  · rw [hH, hseg]
  · rw [hX]
    simp [concatenated, hseg, h0, epoch, (hd 1 (S.state 1 ω)).1]
