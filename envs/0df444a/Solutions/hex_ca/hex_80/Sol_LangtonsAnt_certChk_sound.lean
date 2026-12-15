-- Prove2me | solution 1 for LangtonsAnt.certChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:04.036632+00:00
-- url     : https://prove2.me/submissions/4b987c6a-63a9-4629-baa0-f47617b95cb5

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_ca.hex_ee.Thm_LangtonsAnt_inStrip_add
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_71.hex_f8.Thm_LangtonsAnt_shiftChk_sound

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

/-! ### Comparing two colorings on all cells -/

/-! ### A block, as the checker sees it -/

theorem Block.Ok.col {b : Block} {τ : State} (hb : b.Ok τ) (z : Cell) : b.c.black.contains z = τ.col z := by
  rw [← hb.start]; rfl

theorem Block.Ok.col' {b : Block} {τ : State} (hb : b.Ok τ) (z : Cell) :
    b.c'.black.contains z = (run P τ).col z := by
  rw [← hb.stop]; rfl

theorem Block.Ok.pos {b : Block} {τ : State} (hb : b.Ok τ) : b.c.pos = τ.pos := by
  rw [← hb.start]; rfl

theorem Block.Ok.pos' {b : Block} {τ : State} (hb : b.Ok τ) : b.c'.pos = (run P τ).pos := by
  rw [← hb.stop]; rfl

theorem Block.Ok.dir {b : Block} {τ : State} (hb : b.Ok τ) : b.c.dir = τ.dir := by
  rw [← hb.start]; rfl

theorem Block.Ok.dir' {b : Block} {τ : State} (hb : b.Ok τ) : b.c'.dir = (run P τ).dir := by
  rw [← hb.stop]; rfl

/-- A property of all cells of the list `ps` holds for the cells of the ant in the block. -/
theorem Block.Ok.all_ps {b : Block} {τ : State} (hb : b.Ok τ) {q : Cell → Bool}
    (h : b.ps.all q = true) : ∀ i, i < P → q (run i τ).pos = true := by
  intro i hi
  rw [List.all_eq_true] at h
  exact h _ (by rw [hb.ps]; exact mem_posList P τ i hi)

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {w : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {r : Strip}
    (h : certChk w b r = true) : HighwayCert P w.vec (fun z => inStrip w r z = true) τ := by
  unfold certChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun z hz => inStrip_add w r z hz, fun j hj => hb.all_ps h3 j hj, ?_, ?_, ?_⟩
  · have := of_decide_eq_true h2
    rw [hb.dir', hb.dir] at this
    exact this
  · have := of_decide_eq_true h1
    rw [hb.pos', hb.pos] at this
    exact this
  · intro z hz
    have key := shiftChk_sound (f := fun z => b.c.black.contains z) (g := fun z => b.c'.black.contains z)
      (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz))
      (fun z hz => hb.blk' z (by rw [← hb.col' z]; exact hz)) h4 z hz
    rw [← hb.col' (z + w.vec), ← hb.col z]
    exact key
