-- Prove2me | solution 1 for LangtonsAnt.seam_stack
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:20.351475+00:00
-- url     : https://prove2.me/submissions/2c0029e7-d207-4b89-b9f0-283ef4e4e7c0

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
import Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos
import Theorems.hex_72.hex_58.Thm_LangtonsAnt_stretchN_col
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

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

theorem Layer.app_col (A : Layer) (σ : State) (y : Cell) : (A.app σ).col y = σ.col (A.pl y) :=
  stretchN_col A.L A.s A.n σ y

theorem stack_col : ∀ (As : List Layer) (σ : State) (y : Cell), (stack As σ).col y = σ.col (pls As y)
  | [], _, _ => rfl
  | A :: As, σ, y => by
    show (A.app (stack As σ)).col y = σ.col (pls As (A.pl y))
    rw [A.app_col, stack_col As σ]

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

theorem pls_lev : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ z, lo ≤ L.lev z → L.lev z < hi → L.lev (pls As z) = L.lev z
  | [], _, _, _, _ => rfl
  | A :: As, h, z, h1, h2 => by
    have e := h.1.pl_lev z h1 h2
    show L.lev (pls As (A.pl z)) = L.lev z
    rw [pls_lev h.2 (A.pl z) (by omega) (by omega), e]

theorem pls_sub : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ z, lo + 4 ≤ L.lev z → L.lev z < hi → pls As (z - L.u) = pls As z - L.u
  | [], _, _, _, _ => rfl
  | A :: As, h, z, h1, h2 => by
    have e := h.1.pl_lev z (by omega) h2
    show pls As (A.pl (z - L.u)) = pls As (A.pl z) - L.u
    rw [h.1.pl_sub z h1 h2]
    exact pls_sub h.2 (A.pl z) (by omega) (by omega)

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
theorem solution {L : Leveling} {s s' : Int} (hs : s ≤ s') (n : Nat) {τ : State} {Cs : List Layer}
    (ht : All (Transp L (s - 4) s') Cs)
    (hper : ∀ z, s ≤ L.lev z → L.lev z < s' → τ.col z = τ.col (z - L.u))
    (hant : L.lev τ.pos < s ∨ s' ≤ L.lev τ.pos) :
    stretchN L s n (stack Cs τ) = stretchN L s' n (stack Cs τ) := by
  apply stretchN_seam L s s' hs n (stack Cs τ)
  · intro z h1 h2
    have e := pls_lev ht z (by omega) h2
    rw [stack_col, stack_col, pls_sub ht z (by omega) h2]
    exact hper (pls Cs z) (by omega) (by omega)
  · rw [stack_pos]
    rcases hant with h | h
    · left
      exact mvs_lt ht (by omega) hs _ h
    · right
      exact mvs_ge ht (by omega) (Int.le_refl _) _ h
