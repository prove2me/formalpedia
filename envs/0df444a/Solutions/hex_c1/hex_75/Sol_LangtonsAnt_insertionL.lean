-- Prove2me | solution 1 for LangtonsAnt.insertionL
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:19.292812+00:00
-- url     : https://prove2.me/submissions/624bd180-b6e4-4bb0-b6e5-0b4fc27dd9c4

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_c4.hex_1a.Thm_LangtonsAnt_backward_stack
import Theorems.hex_64.hex_1c.Thm_LangtonsAnt_forward_stack
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
import Theorems.hex_c5.hex_29.Thm_LangtonsAnt_seam_stack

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

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-! ### The guard and the Insertion Theorem -/

/-- The stack of a guard is stacked. -/
theorem GuardedL.stacked {P : Nat} {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer} {K : Nat}
    (h : GuardedL P σ As₀ τ As K) : Stacked As := by
  induction h with
  | start h => exact h
  | step _ _ ih => exact ih
  | seamUp _ _ _ _ _ _ h _ => exact h
  | seamDown _ _ _ _ _ _ h _ => exact h
  | forward _ _ _ _ _ _ h _ => exact h
  | backward _ _ _ _ _ _ h _ => exact h

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {P : Nat} (hP : 0 < P) {σ : State} {As₀ : List Layer} {τ : State} {As : List Layer}
    {K : Nat} (h : GuardedL P σ As₀ τ As K) :
    ∃ k, run k σ = τ ∧ run (k + K) (stack As₀ σ) = stack As τ := by
  induction h with
  | start _ => exact ⟨0, rfl, rfl⟩
  | @step τ As K hprev hs ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k + 1, by rw [run_add, e1]; rfl, ?_⟩
    have e : k + 1 + K = (k + K) + 1 := by omega
    rw [e, run_add, e2]
    exact run_stack 1 hprev.stacked hs
  | @seamUp τ Bs Cs A K s' _ hs hper hant ht _ ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    rw [e2, stack_append, stack_append]
    show stack Bs (stretchN A.L A.s A.n (stack Cs τ)) = stack Bs (stretchN A.L s' A.n (stack Cs τ))
    rw [seam_stack hs A.n ht hper hant]
  | @seamDown τ Bs Cs A K s' _ hs hper hant ht _ ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    rw [e2, stack_append, stack_append]
    show stack Bs (stretchN A.L A.s A.n (stack Cs τ)) = stack Bs (stretchN A.L s' A.n (stack Cs τ))
    rw [seam_stack hs A.n ht hper hant]
  | @forward τ Bs Cs A K s' hprev hc hsC ht hside _ ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + (K + P * A.n) = (k + K) + P * A.n := by omega
    rw [e, run_add, e2]
    exact (forward_stack hP hprev.stacked hc hsC ht hside).1
  | @backward τ Bs Cs A K s' hprev hc hsC ht hside _ ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + (K + P * A.n) = (k + K) + P * A.n := by omega
    rw [e, run_add, e2]
    exact (backward_stack hP hprev.stacked hc hsC ht hside).1
