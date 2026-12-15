-- Prove2me | solution 1 for LangtonsAnt.Transp.perp
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:36.939183+00:00
-- url     : https://prove2.me/submissions/dd89e458-c099-4c10-af00-f399de7c969e

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany

/-
The Insertion Theorem for any number of stretches.

`Stretch.lean` proves the Insertion Theorem for one stretch and for two stretches that are
perpendicular or lie along the same leveling. Here the number of stretches is arbitrary, and two
of them may also have opposite directions.

A *layer* is a stretch: a leveling, a seam and a number of periods. A *stack* is a list of layers;
`stack As σ` applies them to the state `σ`, the last layer of the list first, so that the first
layer of the list is the outermost one.

The three mutual positions of two stretches (perpendicular, the same direction, opposite
directions) enter through one notion. A layer `A` is *transparent* for the levels `[lo, hi)` of a
leveling `L` (`Transp L lo hi A`) if, as far as these levels are concerned, the stretch `A` does
nothing: it keeps the `L`-levels of the cells there, commutes there with the translation by the
vector of `L`, and moves no cell across the two ends of the interval. A stack is `Stacked` if
every layer is transparent, on the four levels under the seam of every layer outside it.

Formalized here:

* `Transp.perp`, `Transp.above`, `Transp.below` : a layer is transparent for a perpendicular
  leveling on all levels, for its own leveling below its seam, and for the opposite leveling
  beyond its seam;
* `run_stack` : a run that crosses no seam commutes with a stacked stack (Lemma 3.2 for stacks);
* `seam_stack`, `CrossForward.through`, `CrossBackward.through` : the hypotheses of Lemmas 3.3 and 3.4
  for one layer survive the layers inside it;
* `GuardedL`, `insertionL` : a guard for a stack, with all hypotheses on the base run, and the
  Insertion Theorem: the run of the stretched state is the base run with the periods of every
  crossing inserted;
* `stack_agree`, `insertionL_pos`, `insertionL_highway` : if the guard ends in a state with a
  certificate of the Highway Lemma on a region that lies on one side of every seam, the stretched
  state is on the same highway, moved by the layers whose seams lie below the region;
* `stack_black_iff` : if the fill periods are white, the black cells of the stretched state are
  the black cells of the state, moved by the layers (the members of a family);
* `GuardedPerp.guardedL`, `GuardedPar.guardedL` : the guards of Theorem 3.8 are guards in the
  present sense, so that theorem is a special case.

As in `Stretch.lean`, nothing depends on the rule of the ant beyond `step`, or on the number 104.

A checker for these guards is in `CheckerMany.lean`, and families with three, four and five
stretches whose guards it has checked are in `FamiliesMany.lean`. The text that goes with this
file is Section 3.8 of `proofs/langtons_ant/two_black_cells.md`.
-/

namespace LangtonsAnt

/-! ### Layers and stacks -/

theorem Layer.mv_high (A : Layer) {z : Cell} (h : A.s ≤ A.L.lev z) : A.mv z = z + Cell.nsmul A.n A.L.u := by
  show (if A.L.lev z < A.s then z else z + Cell.nsmul A.n A.L.u) = z + Cell.nsmul A.n A.L.u
  rw [if_neg (by omega)]

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-! ### The guard and the Insertion Theorem -/

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {L : Leveling} {A : Layer} (h : Perp L A.L) (lo hi : Int) : Transp L lo hi A := by
  have hmv : ∀ p, L.lev (A.mv p) = L.lev p := by
    intro p
    by_cases hp : A.L.lev p < A.s
    · rw [A.mv_low hp]
    · rw [A.mv_high (by omega), h.lev₁_nsmul]
  refine ⟨fun z _ _ => h.lev₁_sub_nsmul _ z, fun z _ _ => ?_, fun p _ _ => hmv p, fun p _ _ => ?_,
    fun p hp => by rw [hmv p]; exact hp, fun p hp => by rw [hmv p]; exact hp⟩
  · show z - L.u - Cell.nsmul (shiftCount A.s A.n (A.L.lev (z - L.u))) A.L.u
        = z - Cell.nsmul (shiftCount A.s A.n (A.L.lev z)) A.L.u - L.u
    rw [h.lev₂_sub]
    apply Cell.ext <;> simp <;> omega
  · have e : A.L.lev (p + L.u) = A.L.lev p := h.lev₂ p
    by_cases hp : A.L.lev p < A.s
    · rw [A.mv_low hp, A.mv_low (z := p + L.u) (by omega)]
    · rw [A.mv_high (z := p) (by omega), A.mv_high (z := p + L.u) (by omega)]
      exact Cell.add_right_comm _ _ _
