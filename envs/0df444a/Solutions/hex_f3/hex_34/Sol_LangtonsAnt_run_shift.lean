-- Prove2me | solution 1 for LangtonsAnt.run_shift
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:21.703877+00:00
-- url     : https://prove2.me/submissions/c4a1c0b6-dcb2-4258-b870-4ced7afeb9da

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma

/-
The Highway Lemma: if, inside a region `R` with `R + v ⊆ R`, the world after
one period is the old world shifted by `v`, and the ant did not leave `R`
during that period, then the ant's motion is periodic with drift `v` forever.
-/

namespace LangtonsAnt

/-! ### Cell arithmetic -/

/-! ### Translation covariance -/

theorem turn_shift (v : Cell) (s : State) : turn (shift v s) = turn s := by
  simp [turn, shift, Cell.add_sub_cancel]

/-- The rule does not depend on where the origin is. -/
theorem step_shift (v : Cell) (s : State) : step (shift v s) = shift v (step s) := by
  apply State.ext
  · funext z
    simp only [step, shift]
    by_cases h : z = s.pos + v
    · simp [h, Cell.add_sub_cancel]
    · have h' : ¬ z - v = s.pos := fun e => h ((Cell.eq_add_iff_sub_eq z s.pos v).mpr e)
      simp [h, h']
  · simp only [step, turn_shift]
    simp only [shift]
    exact Cell.add_right_comm _ _ _
  · simp only [step, turn_shift]
    simp only [shift]

/-! ### Locality -/

/-! ### The induction -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (v : Cell) (n : Nat) (s : State) : run n (shift v s) = shift v (run n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run_succ, step_shift, ih, run_succ]
