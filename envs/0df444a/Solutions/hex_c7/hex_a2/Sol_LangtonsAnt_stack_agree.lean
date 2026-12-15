-- Prove2me | solution 1 for LangtonsAnt.stack_agree
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:22.385678+00:00
-- url     : https://prove2.me/submissions/1b61a3e5-6c9a-4c45-bc1b-1bbd7dc1b581

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_5d.hex_a6.Thm_LangtonsAnt_agree_stretchN_high
import Theorems.hex_78.hex_2b.Thm_LangtonsAnt_agree_stretchN_low
import Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
import Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt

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

theorem Agree.trans {R : Cell → Prop} {s t u : State} (h₁ : Agree R s t) (h₂ : Agree R t u) : Agree R s u :=
  ⟨h₁.pos.trans h₂.pos, h₁.dir.trans h₂.dir, fun z hz => (h₁.col z hz).trans (h₂.col z hz)⟩

/-- Agreement of translated states, on the translated region. -/
theorem Agree.shift {R : Cell → Prop} {s t : State} (h : Agree R s t) (b : Cell) :
    Agree (fun z => R (z - b)) (shift b s) (shift b t) := by
  refine ⟨?_, h.dir, fun z hz => h.col (z - b) hz⟩
  show s.pos + b = t.pos + b
  rw [h.pos]

theorem Cell.sub_sub (a b c : Cell) : a - b - c = a - (c + b) := by
  apply Cell.ext <;> simp <;> omega

theorem shift_shift (a b : Cell) (τ : State) : shift b (shift a τ) = shift (a + b) τ := by
  apply State.ext
  · funext z
    show τ.col (z - b - a) = τ.col (z - (a + b))
    rw [Cell.sub_sub]
  · exact Cell.add_assoc _ _ _
  · rfl

theorem shift_zero (τ : State) : shift ⟨0, 0⟩ τ = τ := by
  apply State.ext
  · funext z
    show τ.col (z - ⟨0, 0⟩) = τ.col z
    congr 1
    apply Cell.ext <;> simp
  · apply Cell.ext <;> simp [shift]
  · rfl

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {R : Cell → Prop} {τ : State} (hant : R τ.pos) :
    ∀ {As : List Layer}, Stacked As → Sided R As →
      ∃ a : Cell, (∀ z, R z → mvs As z = z + a) ∧ Agree (fun z => R (z - a)) (shift a τ) (stack As τ)
| [], _, _ => by
    refine ⟨⟨0, 0⟩, fun z _ => ?_, ?_⟩
    · show z = z + ⟨0, 0⟩
      apply Cell.ext <;> simp
    · rw [shift_zero]
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | A :: As, hst, hside => by
    obtain ⟨a, hmv, hag⟩ := solution hant hst.2 hside.2
    -- the ant of the inner stack lies in the moved region
    have hantX : R ((stack As τ).pos - a) := by
      rw [← hag.pos]
      show R (τ.pos + a - a)
      rw [Cell.add_sub_cancel]
      exact hant
    rcases hside.1 with hlow | hhigh
    · -- the moved region is below the seam of `A`
      have hside' : ∀ z, R (z - a) → A.L.lev z < A.s := by
        intro z hz
        have e : z = mvs As (z - a) := by rw [hmv _ hz, Cell.sub_add_cancel]
        rw [e]
        exact mvs_lt hst.1 (by omega) (Int.le_refl _) _ (hlow _ hz)
      refine ⟨a, fun z hz => ?_, hag.trans (agree_stretchN_low (R := fun z => R (z - a)) A.n hantX hside')⟩
      show A.mv (mvs As z) = z + a
      rw [hmv z hz]
      exact A.mv_low (hside' (z + a) (by show R (z + a - a); rw [Cell.add_sub_cancel]; exact hz))
    · -- the moved region is at or above the seam of `A`
      have hside' : ∀ z, R (z - a) → A.s ≤ A.L.lev z := by
        intro z hz
        have e : z = mvs As (z - a) := by rw [hmv _ hz, Cell.sub_add_cancel]
        rw [e]
        exact mvs_ge hst.1 (by omega) (Int.le_refl _) _ (hhigh _ hz)
      have h1 := (hag.shift (Cell.nsmul A.n A.L.u)).trans
        (agree_stretchN_high (R := fun z => R (z - a)) A.n hantX hside')
      rw [shift_shift] at h1
      refine ⟨a + Cell.nsmul A.n A.L.u, fun z hz => ?_, h1.mono (fun z hz => ?_)⟩
      · show A.mv (mvs As z) = z + (a + Cell.nsmul A.n A.L.u)
        rw [hmv z hz, ← Cell.add_assoc]
        exact A.mv_high (hside' (z + a) (by show R (z + a - a); rw [Cell.add_sub_cancel]; exact hz))
      · show R (z - Cell.nsmul A.n A.L.u - a)
        rw [Cell.sub_sub]
        exact hz
