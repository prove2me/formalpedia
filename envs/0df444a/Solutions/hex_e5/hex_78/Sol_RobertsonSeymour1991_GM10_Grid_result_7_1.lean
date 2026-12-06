-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.Grid.result_7_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:23:41.419121+00:00
-- url     : https://prove2.me/submissions/22a37cb3-4838-427d-b9e1-61247e9e3483

import Mathlib
import Definitions.hex_7a.hex_36.Def_RobertsonSeymour1991_GM10_Grid_GridHypergraph

open RobertsonSeymour1991.GM10.Grid

namespace GM10R71

abbrev G (θ : ℕ) := RobertsonSeymour1986.GM5.grid θ

/-- Along a line of grid vertices avoiding `∂X`, an `X`-edge at one vertex forces every edge at
every vertex of the line into `X`. -/
theorem line_all_in (θ : ℕ) (X : Set (G θ).edgeSet) (L : Fin θ → Fin θ × Fin θ)
    (hadj : ∀ m m' : Fin θ, m.val + 1 = m'.val → (G θ).Adj (L m) (L m'))
    (hnb : ∀ m, L m ∉ boundary θ X) (i : Fin θ)
    (hi : ∃ e ∈ X, L i ∈ (e : Sym2 (Fin θ × Fin θ))) :
    ∀ m : Fin θ, ∀ e : (G θ).edgeSet, L m ∈ (e : Sym2 (Fin θ × Fin θ)) → e ∈ X := by
  have prop : ∀ m, (∃ e ∈ X, L m ∈ (e : Sym2 (Fin θ × Fin θ))) →
      ∀ e : (G θ).edgeSet, L m ∈ (e : Sym2 (Fin θ × Fin θ)) → e ∈ X := by
    intro m ⟨e, he, hm⟩ e' hm'
    by_contra h
    exact hnb m ⟨e, he, hm, e', h, hm'⟩
  have step : ∀ m m' : Fin θ, m.val + 1 = m'.val →
      ((∃ e ∈ X, L m ∈ (e : Sym2 (Fin θ × Fin θ))) ↔
        ∃ e ∈ X, L m' ∈ (e : Sym2 (Fin θ × Fin θ))) := by
    intro m m' h
    have hmem : s(L m, L m') ∈ (G θ).edgeSet := hadj m m' h
    constructor
    · intro hg
      exact ⟨⟨_, hmem⟩, prop m hg ⟨_, hmem⟩ (Sym2.mem_mk_left _ _), Sym2.mem_mk_right _ _⟩
    · intro hg
      exact ⟨⟨_, hmem⟩, prop m' hg ⟨_, hmem⟩ (Sym2.mem_mk_right _ _), Sym2.mem_mk_left _ _⟩
  have up : ∀ d : ℕ, ∀ m : Fin θ, m.val = i.val + d →
      ∃ e ∈ X, L m ∈ (e : Sym2 (Fin θ × Fin θ)) := by
    intro d
    induction d with
    | zero => intro m hm; rw [show m = i from Fin.ext (by simpa using hm)]; exact hi
    | succ d ih =>
      intro m hm
      have hlt : i.val + d < θ := by omega
      exact (step ⟨i.val + d, hlt⟩ m (by simp; omega)).1 (ih _ rfl)
  have down : ∀ d : ℕ, ∀ m : Fin θ, i.val = m.val + d →
      ∃ e ∈ X, L m ∈ (e : Sym2 (Fin θ × Fin θ)) := by
    intro d
    induction d with
    | zero => intro m hm; rw [show m = i from Fin.ext (by simpa using hm.symm)]; exact hi
    | succ d ih =>
      intro m hm
      have hlt : m.val + 1 < θ := by omega
      exact (step m ⟨m.val + 1, hlt⟩ rfl).2 (ih _ (by simp; omega))
  intro m
  apply prop
  rcases le_total i.val m.val with h | h
  · exact up (m.val - i.val) m (by omega)
  · exact down (i.val - m.val) m (by omega)

theorem exists_nbr (θ : ℕ) (hθ : 2 ≤ θ) (j : Fin θ) :
    ∃ j' : Fin θ, |((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)| = 1 := by
  by_cases h : j.val + 1 < θ
  · exact ⟨⟨j.val + 1, h⟩, by simp⟩
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    simp only
    rw [Nat.cast_sub (by omega)]
    simp

theorem col_of_row (θ : ℕ) (hθ : 2 ≤ θ) (X : Set (G θ).edgeSet) (i j : Fin θ)
    (hrow : rowEdges θ i ⊆ X) (hcol : ¬ colEdges θ j ⊆ X) :
    ∃ v ∈ boundary θ X, v.2 = j := by
  by_contra hno
  push Not at hno
  obtain ⟨j', hj'⟩ := exists_nbr θ hθ j
  have hmem : s((i, j), (i, j')) ∈ (G θ).edgeSet := by
    show (G θ).Adj _ _
    simp [RobertsonSeymour1986.GM5.grid, hj']
  have hin : (⟨_, hmem⟩ : (G θ).edgeSet) ∈ X := by
    apply hrow
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rfl
  have key := line_all_in θ X (fun m => (m, j))
    (by
      intro m m' h
      show |((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ)| + |((j : ℕ) : ℤ) - ((j : ℕ) : ℤ)| = 1
      rw [← h]; simp)
    (fun m hm => hno _ hm rfl) i ⟨_, hin, Sym2.mem_mk_left _ _⟩
  apply hcol
  intro e he
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (e : Sym2 (Fin θ × Fin θ))
  have ha : a ∈ (e : Sym2 (Fin θ × Fin θ)) := by rw [← hab]; exact Sym2.mem_mk_left _ _
  have := he a ha
  exact key a.1 e (by simpa [← this] using ha)

theorem row_of_col (θ : ℕ) (hθ : 2 ≤ θ) (X : Set (G θ).edgeSet) (i j : Fin θ)
    (hcol : colEdges θ j ⊆ X) (hrow : ¬ rowEdges θ i ⊆ X) :
    ∃ v ∈ boundary θ X, v.1 = i := by
  by_contra hno
  push Not at hno
  obtain ⟨i', hi'⟩ := exists_nbr θ hθ i
  have hmem : s((i, j), (i', j)) ∈ (G θ).edgeSet := by
    show (G θ).Adj _ _
    simp [RobertsonSeymour1986.GM5.grid, hi']
  have hin : (⟨_, hmem⟩ : (G θ).edgeSet) ∈ X := by
    apply hcol
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rfl
  have key := line_all_in θ X (fun m => (i, m))
    (by
      intro m m' h
      show |((i : ℕ) : ℤ) - ((i : ℕ) : ℤ)| + |((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ)| = 1
      rw [← h]; simp)
    (fun m hm => hno _ hm rfl) j ⟨_, hin, Sym2.mem_mk_left _ _⟩
  apply hrow
  intro e he
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (e : Sym2 (Fin θ × Fin θ))
  have ha : a ∈ (e : Sym2 (Fin θ × Fin θ)) := by rw [← hab]; exact Sym2.mem_mk_left _ _
  have := he a ha
  exact key a.2 e (by simpa [← this] using ha)

theorem card_ge (θ : ℕ) (X : Set (G θ).edgeSet) (p : Fin θ × Fin θ → Fin θ)
    (h : ∀ k : Fin θ, ∃ v ∈ boundary θ X, p v = k) : θ ≤ (boundary θ X).ncard := by
  choose f hf hfp using h
  have hinj : Function.Injective f := by
    intro a b hab
    rw [← hfp a, ← hfp b, hab]
  calc θ = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ (boundary θ X).ncard := Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact hf k)

end GM10R71

theorem solution (θ : ℕ) (hθ : 2 ≤ θ)
    (X : Set (RobertsonSeymour1986.GM5.grid θ).edgeSet)
    (hboundary : (RobertsonSeymour1991.GM10.Grid.boundary θ X).ncard < θ) :
    (∃ i : Fin θ, RobertsonSeymour1991.GM10.Grid.rowEdges θ i ⊆ X) ↔
      ∃ j : Fin θ, RobertsonSeymour1991.GM10.Grid.colEdges θ j ⊆ X := by
  constructor
  · rintro ⟨i, hi⟩
    by_contra hno
    push Not at hno
    exact absurd (GM10R71.card_ge θ X Prod.snd
      (fun j => GM10R71.col_of_row θ hθ X i j hi (hno j))) (not_le.2 hboundary)
  · rintro ⟨j, hj⟩
    by_contra hno
    push Not at hno
    exact absurd (GM10R71.card_ge θ X Prod.fst
      (fun i => GM10R71.row_of_col θ hθ X i j hj (hno i))) (not_le.2 hboundary)
