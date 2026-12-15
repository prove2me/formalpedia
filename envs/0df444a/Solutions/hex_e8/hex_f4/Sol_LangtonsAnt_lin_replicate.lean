-- Prove2me | solution 1 for LangtonsAnt.lin_replicate
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:26.054765+00:00
-- url     : https://prove2.me/submissions/814e27af-80eb-405c-812b-595dbd4c0b46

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

private theorem bx_add_zero (a : Cell) : a + ⟨0, 0⟩ = a := by
  apply Cell.ext <;> simp

private theorem bx_nsmul_zero (n : Nat) : Cell.nsmul n ⟨0, 0⟩ = ⟨0, 0⟩ := by
  apply Cell.ext <;> simp [Cell.nsmul]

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
theorem solution (ν : Nat → Nat) : ∀ (k i : Nat), lin ν i (List.replicate k ⟨0, 0⟩) = ⟨0, 0⟩
| 0, _ => rfl
  | k + 1, i => by
    show Cell.nsmul (ν i) ⟨0, 0⟩ + lin ν (i + 1) (List.replicate k ⟨0, 0⟩) = ⟨0, 0⟩
    rw [solution ν k (i + 1), bx_nsmul_zero]
    exact bx_add_zero _
