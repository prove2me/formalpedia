-- Prove2me | solution 1 for LangtonsAnt.bndOf_ok
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:31.183526+00:00
-- url     : https://prove2.me/submissions/6d9d5667-e95e-4d32-9510-6754cdedaeea

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast

/-
A window of the grid as an array of bytes: a faster search for the highway of a single state.

The checker computes with a hash set of black cells (`CSt`), and a step of the ant costs a look-up
and an insertion or a deletion in that set. For the states with three near cells, of which there
are several thousand million, this file has a second representation: the cells `(x, y)` with
`o.x ≤ x < o.x + 512` and `o.y ≤ y < o.y + 512` are the bytes of an array, and all other cells
are white. A step reads and writes one byte.

* `wrun2` runs the ant in the window, and gives up when it would leave the window; `wrun2_sound`:
  what it returns is the state of the run.
* `wcert` tests the hypotheses of the Highway Lemma for a block on the smallest half-strip that
  contains the cells of the block, as `certChk` does. It cannot go through a list of the black
  cells; it goes through the cells of the half-strip up to a level above which no cell is black.
  Such a level is known for each of the four drifts (`Bound`, `Bnd`): a block raises it by at
  most 104.
* `wfind` is the search of `findSparse` in the window; `wfind_sound`: if it returns `true`, the
  state has a certificate of the Highway Lemma after some number of blocks.
* `fastNear` is the walk of `walkNear` for the last level: it keeps the window of the walk next
  to its hash set, and for a cell on which the ant stands for the first time it first tries
  `wfind` in a copy of the window with that cell made black, and `singleFrom` if that gives up.
  `fastNear_sound`: it closes what `walkNear singleFrom` closes.
* `single3` is the search for a state from its start: in a window first.

Nothing here is trusted beyond the kernel: the functions are proved correct for whatever they
return, and where the window is too small they return `false` and the caller takes the old way.
-/

namespace LangtonsAnt

/-! ### Arrays of bytes -/

/-! ### The window -/

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

theorem bnd_foldl (d : Drift) : ∀ (l : List Cell) (b : Bound),
    b.get d ≤ (l.foldl (fun b z => b.incl z 0) b).get d ∧
      ∀ z, z ∈ l → d.lev z ≤ (l.foldl (fun b z => b.incl z 0) b).get d
  | [], b => ⟨Int.le_refl _, fun z hz => absurd hz (by simp)⟩
  | a :: l, b => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := bnd_foldl d l (b.incl a 0)
    have h3 := b.le_incl a 0 d
    have h4 := b.lev_le_incl a 0 d
    refine ⟨by omega, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with e | hz'
    · rw [e]
      omega
    · exact h2 z hz'

end LangtonsAnt

open LangtonsAnt in
theorem solution (c : CSt) : Bnd (bndOf c) c.abs := by
  intro z hz d
  unfold bndOf
  rw [Std.HashSet.fold_eq_foldl_toList]
  exact (bnd_foldl d _ _).2 z (mem_toList_of_contains c.black z hz)
