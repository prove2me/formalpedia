-- Prove2me | solution 1 for LangtonsAnt.onHighway_of_chains
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:30.789104+00:00
-- url     : https://prove2.me/submissions/9a381237-6fc6-46d3-974b-8b0322b73d6c

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
import Theorems.hex_41.hex_04.Thm_LangtonsAnt_OnHighway_of_reaches
import Theorems.hex_0d.hex_f8.Thm_LangtonsAnt_OnHighway_of_rotS
import Theorems.hex_bd.hex_5f.Thm_LangtonsAnt_OnHighway_of_shift
import Theorems.hex_fd.hex_6b.Thm_LangtonsAnt_chain_extend

/-
Contact chains, and the reduction of the highway conjecture to them
(`proofs/langtons_ant/highway_conjecture_attempt_3.md`, Section 3.1, Proposition 3.1).

Put the ant at the origin, heading north, on a grid with finitely many black cells. A black cell on
which the ant never stands does not matter, and a black cell matters only from the time at which the
ant first stands on it ("first contact", `Agree.run` of `HighwayLemma.lean`). So the cells can be
taken in the order in which the ant meets them. A *contact chain* is a sequence of distinct cells
`z₁, …, z_k` such that the ant of the grid with the black cells `z₁, …, z_{j-1}` stands on `z_j`, for
the first time at a time `t_j`, and `t₁ < t₂ < … < t_k`.

* `contact_chain`: for every finite list `A` of cells there is a contact chain of cells of `A`, with
  at most as many cells, whose ant is at all times where the ant of `A` is.
* `good_of_chains`: if every contact chain of at most `m` cells reaches the highway, so does every
  grid with at most `m` black cells. This is Proposition 3.1 of the note.
* `atMostBlack_iff_chains`, `highwayConjecture_iff_chains`: the same for the ant on any cell with any
  heading, as an equivalence; the second is the statement for all finite grids at once, which is
  the highway conjecture (Claim C). Nothing here proves the conjecture: the theorems say which
  states it is about.
* `three_cells_of_chains`, `at_most_three_black_cells`: the case of three cells written out. If the
  three checks of the theorem for two cells succeed (`TwoCells.lean`), and if the grid with the
  black cells `a`, `b`, `c` reaches the highway for every contact chain `(a, b, c)`, then every grid
  with at most three black cells reaches the highway. This is the reduction of
  `two_black_cells.md`, Section 6.1, one level higher; what a proof for three cells has to cover
  are the contact chains of three cells, and nothing else.

In `Chain ζ T` the list `ζ` has the cell that was met last at its head. A state depends on the
members of its list only (`ofCells_congr`), so the order is a convention.

The theorems of this file depend on the three standard axioms or on fewer.
-/

namespace LangtonsAnt

/-! ### Lists of black cells -/

/-- A grid whose ant is always where the ant of a grid that reaches the highway is. -/
theorem Good.of_pos_eq {l l' : List Cell}
    (h : ∀ t, (run t (ofCells l')).pos = (run t (ofCells l)).pos) (hg : Good l) : Good l' := by
  obtain ⟨w, hw⟩ := hg
  exact ⟨w, hw.of_pos_eq h⟩

/-! ### Contact chains -/

/-- **Every finite grid has the positions of a contact chain** of its own black cells: the cells on
which its ant stands, in the order in which it meets them. -/
theorem contact_chain (A : List Cell) :
    ∃ ζ T, Chain ζ T ∧ (∀ z, z ∈ ζ → z ∈ A) ∧ ζ.length ≤ A.length ∧
      ∀ t, (run t (ofCells A)).pos = (run t (ofCells ζ)).pos := by
  obtain ⟨ζ, T, hc, hmem, hlen, hpos⟩ :=
    chain_extend A.length A [] 0 (Nat.le_refl _) Chain.nil (fun _ _ h => by cases h)
      (fun s hs => absurd hs (Nat.not_lt_zero s))
  refine ⟨ζ, T, hc, fun z hz => ?_, ?_, fun t => ?_⟩
  · rcases hmem z hz with h | h
    · cases h
    · exact h
  · simpa using hlen
  · rw [← hpos t, List.nil_append]

/-- **[A3, Proposition 3.1].** If every contact chain of at most `m` cells reaches the highway, so
does every grid with at most `m` black cells (the ant at the origin, heading north). -/
theorem good_of_chains (m : Nat) (h : ∀ ζ T, Chain ζ T → ζ.length ≤ m → Good ζ)
    (A : List Cell) (hA : A.length ≤ m) : Good A := by
  obtain ⟨ζ, T, hc, _, hlen, hpos⟩ := contact_chain A
  exact (h ζ T hc (by omega)).of_pos_eq hpos

/-! ### Any starting cell and any heading

`AtMostBlack m σ` (`Statement.lean`): the black cells of the grid are the entries of a list of
length at most `m`. -/

theorem AtMostBlack.rotS {m : Nat} {σ : State} (h : AtMostBlack m σ) : AtMostBlack m (rotS σ) := by
  obtain ⟨A, hA, hcol⟩ := h
  refine ⟨A.map rotC, by rw [List.length_map]; exact hA, fun z => ?_⟩
  show σ.col (rotA z) = true ↔ _
  rw [hcol, List.mem_map]
  constructor
  · intro h
    exact ⟨rotA z, h, rotC_rotA z⟩
  · rintro ⟨x, hx, e⟩
    rw [← e, rotA_rotC]
    exact hx

theorem AtMostBlack.shift {m : Nat} {σ : State} (v : Cell) (h : AtMostBlack m σ) :
    AtMostBlack m (shift v σ) := by
  obtain ⟨A, hA, hcol⟩ := h
  refine ⟨A.map (fun x => x + v), by rw [List.length_map]; exact hA, fun z => ?_⟩
  show σ.col (z - v) = true ↔ _
  rw [hcol, List.mem_map]
  constructor
  · intro h
    exact ⟨z - v, h, Cell.sub_add_cancel z v⟩
  · rintro ⟨x, hx, e⟩
    rw [← e, Cell.add_sub_cancel]
    exact hx

/-- A state with the ant at the origin, heading north, is the state of the list of its black cells. -/
theorem eq_ofCells {σ : State} {A : List Cell} (hcol : ∀ z, σ.col z = true ↔ z ∈ A)
    (hdir : σ.dir = Dir.N) (hpos : σ.pos = ⟨0, 0⟩) : σ = ofCells A := by
  apply State.ext
  · funext z
    show σ.col z = decide (z ∈ A)
    rw [Bool.eq_iff_iff, hcol, decide_eq_true_iff]
  · exact hpos
  · exact hdir

/-- From the ant at the origin, heading north, to any starting cell and any heading: a property of
grids that is kept by translations and quarter turns. -/
theorem onHighway_of_origin {C : State → Prop}
    (hrot : ∀ σ, C σ → C (rotS σ)) (hshift : ∀ σ v, C σ → C (LangtonsAnt.shift v σ))
    (horigin : ∀ σ, C σ → σ.dir = Dir.N → σ.pos = ⟨0, 0⟩ → OnHighway σ)
    (σ : State) (h : C σ) : OnHighway σ := by
  have north : ∀ σ : State, C σ → σ.dir = Dir.N → OnHighway σ := by
    intro σ h hdir
    apply OnHighway.of_shift (⟨0, 0⟩ - σ.pos)
    apply horigin _ (hshift _ _ h) hdir
    show σ.pos + (⟨0, 0⟩ - σ.pos) = ⟨0, 0⟩
    apply Cell.ext <;> simp <;> omega
  cases hd : σ.dir with
  | N => exact north σ h hd
  | W =>
    apply OnHighway.of_rotS
    exact north _ (hrot _ h) (by show σ.dir.right = Dir.N; rw [hd]; rfl)
  | S =>
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    exact north _ (hrot _ (hrot _ h)) (by show σ.dir.right.right = Dir.N; rw [hd]; rfl)
  | E =>
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    apply OnHighway.of_rotS
    exact north _ (hrot _ (hrot _ (hrot _ h)))
      (by show σ.dir.right.right.right = Dir.N; rw [hd]; rfl)

/-! ### Three cells -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (m : Nat) (h : ∀ ζ T, Chain ζ T → ζ.length ≤ m → Good ζ)
    (σ : State) (hσ : AtMostBlack m σ) : OnHighway σ := by
  refine onHighway_of_origin (C := AtMostBlack m) (fun _ => AtMostBlack.rotS)
    (fun _ v => AtMostBlack.shift v) ?_ σ hσ
  intro σ ⟨A, hA, hcol⟩ hdir hpos
  obtain ⟨w, hw⟩ := good_of_chains m h A hA
  rw [eq_ofCells hcol hdir hpos]
  exact OnHighway.of_reaches hw
