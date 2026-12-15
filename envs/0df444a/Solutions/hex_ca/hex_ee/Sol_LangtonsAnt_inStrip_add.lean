-- Prove2me | solution 1 for LangtonsAnt.inStrip_add
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:55.570785+00:00
-- url     : https://prove2.me/submissions/d722f6fa-78cd-4cd5-aec7-c3bba6676f08

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

/-
A checker for guards (`proofs/langtons_ant/two_black_cells.md`, Section 4).

The guard program `proofs/langtons_ant/scripts/langton_guard.c` finds, for a base state and one or two stretches, a
guard in the sense of `Stretch.lean`, and can print it: the rules, with their seams, and the
block of the final certificate. This file defines a function that reads such a list and tests
every hypothesis of every rule, and proves: if the function returns `true`, every member of the
family reaches the highway. So the C program does not have to be trusted; what it prints is
checked.

The checker computes with a finite set of black cells (`Std.HashSet`). All statements "for all
cells of a level" are reduced to statements about the black cells of two states: if the black
cells of a level have black translates, and the black cells of the translated level come from
black cells, the two levels agree everywhere.
-/
import Std.Data.HashSet

namespace LangtonsAnt

/-! ### The computable ant -/

/-! ### Drifts -/

-- the proofs below never need the value of `P`; this keeps the elaborator from unfolding 104 steps

theorem Drift.tr_add_vec (d : Drift) (z : Cell) : d.tr (z + d.vec) = d.tr z := by
  cases d <;> simp [Drift.tr, Drift.vec, Drift.e1, Drift.e2] <;> omega

/-! ### Comparing two colorings on all cells -/

/-! ### A block, as the checker sees it -/

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (w : Drift) (r : Strip) (z : Cell) (h : inStrip w r z = true) :
    inStrip w r (z + w.vec) = true := by
  unfold inStrip at h ⊢
  have h' := of_decide_eq_true h
  apply decide_eq_true
  rw [w.lev_add_vec, w.tr_add_vec]
  omega
