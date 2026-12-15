-- Prove2me | solution 1 for LangtonsAnt.lineCell_length
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:32.653171+00:00
-- url     : https://prove2.me/submissions/ef38d9d8-6b72-4b01-828f-592dccc39c3a

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
import Theorems.hex_82.hex_2b.Thm_LangtonsAnt_addAt_length

/-
From the entries of a list of visited cells to cells of boxes.

An entry of `ListsMany.lean` stands for the cells `cell + Σ ν i · v i + j · dir`, where the sum runs
over the stretches that move the cell and `j` is restricted by the range of the entry. A box
(`CoverBox.lean`) has cells `c + Σ ρ k · V k` with free parameters `ρ k ≥ 0`. This file turns the
one into the other, for a family with `ns` stretches:

* the parameters `0, …, ns - 1` of the box are the numbers of periods of the stretches, and the
  parameter `ns` is the index `j` of the entry;
* for an entry of the block of a crossing of the stretch `i`, whose index is restricted by the
  number `ν i` of periods of that stretch, the parameter `i` of the box is `ν i - j`. This turns
  both ranges `0 ≤ j < ν i` and `1 ≤ j ≤ ν i` into free parameters (and admits `j = 0` and
  `j = ν i` in both cases, which does no harm). The other cells of the state depend on `ν i` as
  well, and are rewritten with `parCell`.

`kidCell_at` and `parCell_at` say that the cell of the entry and the other cells of the member
`ν` are the cells of the box for the parameters `kidNu`.
-/

namespace LangtonsAnt

/-! ### Cells -/

/-! ### Sums of the vectors of a box -/

/-! ### The stretches that move a cell, as vectors of parameters -/

theorem moverVecs_length : ∀ (l : List (Nat × SDrift)) (base : List Cell),
    (moverVecs l base).length = base.length
  | [], _ => rfl
  | x :: l, base => by
    show (addAt x.2.vec x.1 (moverVecs l base)).length = base.length
    rw [addAt_length, moverVecs_length l base]

/-! ### Entries -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ns : Nat) (cs : List Spec) (z : Cell) : (lineCell ns cs z).2.length = ns := by
  show (moverVecs (movedOf cs z) (List.replicate ns ⟨0, 0⟩)).length = ns
  rw [moverVecs_length, List.length_replicate]
