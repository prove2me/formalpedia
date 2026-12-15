-- Prove2me | solution 1 for LangtonsAnt.chain_extend
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:29.925332+00:00
-- url     : https://prove2.me/submissions/4ab085ed-253f-476e-bff2-4fb4d8952a20

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_1a.hex_68.Thm_LangtonsAnt_exists_min
import Theorems.hex_30.hex_3e.Thm_LangtonsAnt_ofCells_congr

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

/-- **First contact.** If the ant of the list `l` stands, before the time `n`, only on cells that
are in both lists or in neither, the ants of the two lists are in the same place at the time `n`. -/
theorem first_contact {l l' : List Cell} (n : Nat)
    (h : ∀ j, j < n → ((run j (ofCells l)).pos ∈ l ↔ (run j (ofCells l)).pos ∈ l')) :
    (run n (ofCells l)).pos = (run n (ofCells l')).pos := by
  have hag : Agree (fun z => z ∈ l ↔ z ∈ l') (ofCells l) (ofCells l') :=
    agree_ofCells (fun _ hz => hz)
  exact (hag.run n h).pos

/-- Removing the entries that fail a test makes a list shorter if some entry fails it. -/
theorem length_filter_lt_of_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length < l.length
  | [], _, h, _ => by cases h
  | y :: l, x, h, hp => by
    have hle := List.length_filter_le p l
    by_cases hy : p y = true
    · have hx : x ∈ l := by
        rcases List.mem_cons.mp h with e | e
        · rw [e] at hp
          rw [hp] at hy
          cases hy
        · exact e
      have ih := length_filter_lt_of_mem p l x hx hp
      rw [List.filter_cons_of_pos hy]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hy]
      simp only [List.length_cons]
      omega

/-! ### Contact chains -/

/-! ### Any starting cell and any heading

`AtMostBlack m σ` (`Statement.lean`): the black cells of the grid are the entries of a list of
length at most `m`. -/

/-! ### Three cells -/

end LangtonsAnt

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (R ζ : List Cell) (T : Nat), R.length ≤ n → Chain ζ T →
    (∀ z, z ∈ R → z ∉ ζ) → (∀ s, s < T → (run s (ofCells ζ)).pos ∉ R) →
    ∃ ζ' T', Chain ζ' T' ∧ (∀ z, z ∈ ζ' → z ∈ ζ ∨ z ∈ R) ∧ ζ'.length ≤ ζ.length + R.length ∧
      ∀ t, (run t (ofCells (ζ ++ R))).pos = (run t (ofCells ζ')).pos := by
  intro n
  induction n with
  | zero =>
    intro R ζ T hn hc _ _
    refine ⟨ζ, T, hc, fun z hz => Or.inl hz, Nat.le_add_right _ _, fun t => ?_⟩
    -- `R` is empty
    have hR : ∀ z, ¬ z ∈ R := fun z hz => by
      have := List.length_pos_of_mem hz
      omega
    rw [ofCells_congr (l := ζ ++ R) (l' := ζ) (fun z => by
      rw [List.mem_append]
      exact ⟨fun h => h.elim id (fun h => absurd h (hR z)), Or.inl⟩)]
  | succ n ih =>
    intro R ζ T hn hc hdisj hclear
    by_cases hv : ∃ t, (run t (ofCells ζ)).pos ∈ R
    · -- the ant of `ζ` meets a cell of `R`, for the first time at the time `t`
      obtain ⟨t, ht, hmin⟩ := exists_min _ hv
      have hTt : T ≤ t := by
        apply Nat.le_of_not_lt
        intro hlt
        exact hclear t hlt ht
      have hfirst : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ (run t (ofCells ζ)).pos :=
        fun s hs e => hmin s hs (e ▸ ht)
      have hc' : Chain ((run t (ofCells ζ)).pos :: ζ) (t + 1) :=
        Chain.cons _ t hc hTt (hdisj _ ht) rfl hfirst
      -- up to the time `t` the new cell changes nothing
      have hsame : ∀ s, s ≤ t →
          (run s (ofCells ((run t (ofCells ζ)).pos :: ζ))).pos = (run s (ofCells ζ)).pos := by
        intro s hs
        refine (first_contact s (fun j hj => ?_)).symm
        rw [List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun e => absurd e (hfirst j (by omega))) id⟩
      -- the other cells of `R`
      have hlen : (R.filter (fun x => !decide (x = (run t (ofCells ζ)).pos))).length < R.length :=
        length_filter_lt_of_mem _ R _ ht (by simp)
      have hmemR : ∀ x, x ∈ R.filter (fun x => !decide (x = (run t (ofCells ζ)).pos)) ↔
          (x ∈ R ∧ x ≠ (run t (ofCells ζ)).pos) := by
        intro x
        rw [List.mem_filter]
        simp
      obtain ⟨ζ', T', hch, hmem, hl, hpos⟩ :=
        ih (R.filter (fun x => !decide (x = (run t (ofCells ζ)).pos)))
          ((run t (ofCells ζ)).pos :: ζ) (t + 1) (by omega) hc'
          (fun x hx => by
            have hx' := (hmemR x).mp hx
            rw [List.mem_cons]
            exact fun h => h.elim hx'.2 (hdisj x hx'.1))
          (fun s hs hx => by
            have hx' := (hmemR _).mp hx
            rw [hsame s (by omega)] at hx'
            by_cases hst : s < t
            · exact hmin s hst hx'.1
            · have e : s = t := by omega
              rw [e] at hx'
              exact hx'.2 rfl)
      refine ⟨ζ', T', hch, fun x hx => ?_, ?_, fun s => ?_⟩
      · rcases hmem x hx with h | h
        · rcases List.mem_cons.mp h with e | e
          · exact Or.inr (e ▸ ht)
          · exact Or.inl e
        · exact Or.inr ((hmemR x).mp h).1
      · simp only [List.length_cons] at hl
        omega
      · rw [← hpos s]
        rw [ofCells_congr (l := ζ ++ R)
          (l' := ((run t (ofCells ζ)).pos :: ζ) ++
            R.filter (fun x => !decide (x = (run t (ofCells ζ)).pos))) (fun x => by
          rw [List.mem_append, List.mem_append, List.mem_cons, hmemR]
          constructor
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · by_cases e : x = (run t (ofCells ζ)).pos
              · exact Or.inl (Or.inl e)
              · exact Or.inr ⟨h, e⟩
          · rintro ((h | h) | h)
            · exact Or.inr (h ▸ ht)
            · exact Or.inl h
            · exact Or.inr h.1)]
    · -- the ant of `ζ` never stands on a cell of `R`
      refine ⟨ζ, T, hc, fun z hz => Or.inl hz, Nat.le_add_right _ _, fun t => ?_⟩
      refine (first_contact t (fun j _ => ?_)).symm
      rw [List.mem_append]
      exact ⟨Or.inl, fun h => h.elim id (fun h => absurd ⟨j, h⟩ hv)⟩
