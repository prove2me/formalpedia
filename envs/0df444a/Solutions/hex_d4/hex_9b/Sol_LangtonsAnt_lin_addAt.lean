-- Prove2me | solution 1 for LangtonsAnt.lin_addAt
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:25.554116+00:00
-- url     : https://prove2.me/submissions/80134272-8885-480e-a31d-f10c922fc46a

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

/-
Boxes, and a checker for coverings of a box
(`proofs/langtons_ant/three_black_cells_covering.md`, Sections 3.2 and 5).

The families of `CoverFamilies.lean` have two black cells and two parameters, and their coverings
have the form of `proofs/langtons_ant/two_black_cells.md`, Section 6.3. Here a family has any number
of cells and of parameters, and a covering may use every guard that the stack checker accepts:
opposite stretches, stretches by several periods, crossings in blocks of any length.

* A *box* is a list of cells, each with a vector for every parameter: `boxAt B ν` is the list of
  the cells `z + Σ ν j · v j`. Every parameter runs through all natural numbers. A lower bound, a
  fixed value and a progression are substitutions `a + b n` for a parameter `n` (`boxSub`), and
  they give a box again (`boxSub_at`).
* A *certificate* is a list of integers, which comes from outside and is not trusted. It is a
  tree, written in prefix form:

      0 f                       the box does not depend on its parameters, and `findSparse` finds
                                the highway of its state within `f` blocks;
      1 line uses               a line of the stack checker, as numbers (below), that the checker
                                accepts, and for every stretch of the line three numbers `j m q`:
                                the box is the family of the line in which that stretch is applied
                                `m + q n` times, where `n` is the parameter `j` of the box;
      2 j δ c₀ … c_{δ-1} c      certificates for the boxes with the parameter `j` equal to
                                `0, …, δ - 1`, and one for the box with the parameter `j` at least `δ`;
      3 j p c₀ … c_{p-1}        certificates for the boxes in which the parameter `j` is `r + p n`,
                                for every `r < p`.

  A line is `kind ns stretches ncells cells final drift nrules rules`, with the numbers of a line
  `CERT` (`kind` 0), `CERTQ` (1) or `CERTP` (2) of the program `stackcheck` in their order.
* `coverBox_sound`: if `coverBox` accepts a certificate for a box, every member of the box reaches
  the highway. `coverTree_sound` is the same with the lines apart: `coverTree` tests the tree and
  returns the lines of its leaves, and the theorem has the answers of the checker for these lines
  as a hypothesis.

What the functions read is not trusted and need not be: the theorem holds whatever the list is.
The test of a leaf compares the box with the family of the line as Lean computes it from the
stretches and the cells of the line (`lineBox`, `lineBox_at`), so that nothing rests on how the
caller understands a line.
-/

namespace LangtonsAnt

/-! ### Sums of cells -/

private theorem bx_nsmul_cell (n : Nat) (x v : Cell) :
    Cell.nsmul n (x + v) = Cell.nsmul n x + Cell.nsmul n v := by
  apply Cell.ext
  · show (n : Int) * (x.x + v.x) = (n : Int) * x.x + (n : Int) * v.x
    rw [Int.mul_add]
  · show (n : Int) * (x.y + v.y) = (n : Int) * x.y + (n : Int) * v.y
    rw [Int.mul_add]

/-! ### Boxes -/

/-! ### Substitutions -/

/-! ### A box without parameters -/

/-! ### The family of a line, as a box -/

/-! ### Lines -/

/-! ### Reading a line

Nothing is proved about these functions, and nothing has to be. They are as strict as the program
`stackcheck` is. -/

/-! ### The pieces of a certificate

A function that reads a certificate returns the rest of the list and the lines of the leaves that
it has read. It does not ask the checker about these lines: the theorems below have the answers
of the checker as a hypothesis, and `coverBox` asks for them at the end. So a caller that has many
boxes with the same lines can ask the checker once for every line. -/

/-! ### Coverings -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (v : Cell) : ∀ (j : Nat) (l : List Cell) (i : Nat), j < l.length →
    lin ν i (addAt v j l) = Cell.nsmul (ν (i + j)) v + lin ν i l
| 0, [], _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, h => absurd h (Nat.not_lt_zero _)
  | 0, x :: xs, i, _ => by
    show Cell.nsmul (ν i) (x + v) + lin ν (i + 1) xs =
      Cell.nsmul (ν i) v + (Cell.nsmul (ν i) x + lin ν (i + 1) xs)
    rw [bx_nsmul_cell]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
  | j + 1, x :: xs, i, h => by
    have h' : j < xs.length := Nat.lt_of_succ_lt_succ h
    have e : i + (j + 1) = i + 1 + j := by omega
    show Cell.nsmul (ν i) x + lin ν (i + 1) (addAt v j xs) =
      Cell.nsmul (ν (i + (j + 1))) v + (Cell.nsmul (ν i) x + lin ν (i + 1) xs)
    rw [solution ν v j xs (i + 1) h', e]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
