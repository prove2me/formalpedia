-- Prove2me | solution 1 for LangtonsAnt.B1_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:43.596953+00:00
-- url     : https://prove2.me/submissions/3ba66d93-21c5-4bfe-aea8-9744514da6e3

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
import Theorems.hex_44.hex_ce.Thm_LangtonsAnt_closeBox_sound
import Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
import Theorems.hex_5e.hex_74.Thm_LangtonsAnt_fastNear_sound
import Theorems.hex_59.hex_53.Thm_LangtonsAnt_leafWith_sound
import Theorems.hex_96.hex_e7.Thm_LangtonsAnt_leaf_sound
import Theorems.hex_18.hex_5b.Thm_LangtonsAnt_scratch_sound
import Theorems.hex_00.hex_07.Thm_LangtonsAnt_single3_sound

/-
Three black cells: the covering argument, in Lean
(`proofs/langtons_ant/three_black_cells_covering.md`).

The file defines the checks and proves that they imply the theorem:

* `blankCheck` (of `TwoCells.lean`): the blank grid is on its highway from the block 101 on;
* `checkNear3 oracle t` for `t < 104 · 141`: the cell on which the ant of the blank grid stands at
  the time `t`, if this is its first visit, is a *near* first cell, and the state with that cell is
  closed to the depth 2 (`S2`): every second cell, and behind every state with two cells every
  third;
* for `j < 104`: the cell of the time `104 · 141 + j`, if the ant has not been on it since the
  block 101, is the base cell of the family of the *far* first cells of the times
  `104 · 141 + j + 104 n`. `farKids j g` reads a guard of that family from the list `g` and gives
  the boxes of the states with two cells behind it, and `B1 oracle K` closes such a box `K` to the
  depth 1.

`oracle` gives, for every box that comes up, the list of numbers of a tree for it. Neither it nor
the list `g` is trusted: `three_black_cells` holds whenever, for every `t` and every `j`, *some*
oracle and some list make the checks return `true`.

The levels. `S0` is the search for the highway of a state with three cells, from the state of the
run of two cells at the contact with the third. `B0` tests a tree for a box of states with three
cells (`coverBox`). `S1` closes a state with two cells: it walks along its run, searches for the
highway of the state with every near third cell (as `S0` does, but first in a window of bytes,
`fastNear`), and asks `B0` for every box of third cells on the final highway. `B1` tests a
tree for a box of states with two cells; a box without parameters is run from its start and given
to `S1`, and a box that is the family of a line needs its kids, each with `B0`. `S2` closes a
state with one cell in the same way, with `S1` and `B1`.
-/

namespace LangtonsAnt

/-! ### The levels -/

theorem B0_sound (oracle : Box → List Int) : BoxSound 0 (B0 oracle) :=
  fun _ h ν _ _ => closeBox_sound (Q := Good) (fun _ _ hs => single3_sound hs)
    (fun _ _ _ _ hfit hl ν => leaf_sound hfit hl ν) h ν

theorem S1_sound (oracle : Box → List Int) : StateSound 1 (S1 oracle) :=
  closeStateW_sound fastNear_sound (B0_sound oracle)

/-! ### Near first cells -/

/-! ### Far first cells -/

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (oracle : Box → List Int) : BoxSound 1 (B1 oracle) := by
  intro B h ν t hfirst
  exact closeBox_sound (Q := fun ζ => ∀ t, FirstAt ζ t → Closed 1 ζ (t + 1))
    (fun _ _ hs => scratch_sound (S1_sound oracle) hs)
    (fun _ _ _ _ hfit hl ν => leafWith_sound (B0_sound oracle) hfit hl ν) h ν t hfirst
