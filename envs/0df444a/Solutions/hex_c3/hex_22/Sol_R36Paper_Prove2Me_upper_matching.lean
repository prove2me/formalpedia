-- Prove2me | solution 1 for R36Paper.Prove2Me.upper_matching
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-15T13:01:14.166512+00:00
-- url     : https://prove2.me/submissions/fc9858b9-a7f8-4fa5-9686-bd9a881a3bb4

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph Finset

/-
MIT License

Copyright (c) 2026 Mayank Kejriwal

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The MIT licence above does not cover the third-party graph files in
witnesses/exoo and witnesses/alphaevolve; see the README.
-/

/- Module-format adaptation of SmallRamsey/Ramsey.lean, from Mayank Kejriwal's small-ramsey-lean,
   https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85
   MIT licence; see THIRD_PARTY_LICENSE. Original mathematical content retained. -/
/-
  The Ramsey number R(3,3) = 6, stated and proved in Lean.

  In words: among any 6 people there are 3 mutual friends or 3 mutual
  strangers, and 6 is the smallest number for which this is guaranteed.

  Encoding. A red/blue colouring of the complete graph on n vertices is the
  same thing as a graph `G` on n vertices: red edges are the edges of `G`,
  blue edges are the edges of its complement `Gᶜ`. A "red triangle" is a
  3-clique in `G`; a "blue triangle" is a 3-clique in `Gᶜ`.
-/

open SimpleGraph

/-! ## The definitions -/

/-- `RamseyProp s t n`: every red/blue colouring of the complete graph on `n`
vertices contains a red clique of size `s` or a blue clique of size `t`. -/
def RamseyProp (s t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t

/-- The Ramsey number `R(s,t)`: the least `n` for which `RamseyProp s t n`
holds. -/
noncomputable def ramsey (s t : ℕ) : ℕ := sInf {n | RamseyProp s t n}

/-! ## Two small tools -/

/-- "Not triangle-free" simply means "there is a triangle". -/
lemma exists_triangle_iff {V : Type*} {G : SimpleGraph V} :
    ¬ G.CliqueFree 3 ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  unfold CliqueFree
  push Not
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    exact ⟨a, b, c, hab, hac, hbc⟩
  · rintro ⟨a, b, c, hab, hac, hbc⟩
    exact ⟨{a, b, c}, is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩⟩

/-- If the property holds for `m` vertices it holds for any larger number `n`:
just look at the first `m` of the `n` vertices. -/
lemma RamseyProp.mono {s t m n : ℕ} (h : RamseyProp s t m) (hmn : m ≤ n) :
    RamseyProp s t n := by
  intro G
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  rcases h (G.comap f) with h1 | h1
  · left
    exact fun hG => h1 (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)
  · right
    refine fun hG => h1 (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
    intro a b hab
    simpa [compl_adj] using hab

/-! ## Upper bound: 6 vertices always suffice

This is the classical pigeonhole argument, split into two steps. -/

/-- **Step 1.** If some vertex `v` has at least 3 red neighbours `a, b, c`,
we are done: either two of them are joined in red (a red triangle with `v`),
or all three pairs are blue (a blue triangle `a b c`). -/
lemma triangle_of_three_neighbours {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] (h : 2 < G.degree v) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 3 := by
  rw [exists_triangle_iff, exists_triangle_iff]
  -- pick three distinct neighbours of v
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h
  rw [mem_neighborFinset] at ha hb hc
  by_cases h1 : G.Adj a b
  · exact Or.inl ⟨v, a, b, ha, hb, h1⟩          -- red triangle v a b
  by_cases h2 : G.Adj a c
  · exact Or.inl ⟨v, a, c, ha, hc, h2⟩          -- red triangle v a c
  by_cases h3 : G.Adj b c
  · exact Or.inl ⟨v, b, c, hb, hc, h3⟩          -- red triangle v b c
  -- none of ab, ac, bc is red, so all are blue: blue triangle a b c
  exact Or.inr ⟨a, b, c, ⟨hab, h1⟩, ⟨hac, h2⟩, ⟨hbc, h3⟩⟩

/-- **Step 2.** With 6 vertices, vertex `0` has 5 other vertices to connect
to, so at least 3 of those edges have the same colour. Apply Step 1 to that
colour. -/
theorem ramseyProp_3_3_6 : RamseyProp 3 3 6 := by
  intro G
  classical
  -- red degree + blue degree of vertex 0 is 5
  have hdeg : Gᶜ.degree 0 = 6 - 1 - G.degree 0 := by
    simpa using G.degree_compl (0 : Fin 6)
  have hle : G.degree 0 < 6 := by
    simpa using G.degree_lt_card_verts (0 : Fin 6)
  -- so one of them is at least 3
  have hcases : 2 < G.degree 0 ∨ 2 < Gᶜ.degree 0 := by omega
  rcases hcases with h | h
  · exact triangle_of_three_neighbours G 0 h
  · -- same argument with the colours swapped (the complement of Gᶜ is G)
    have := triangle_of_three_neighbours Gᶜ 0 h
    rw [compl_compl] at this
    exact this.symm

/- Module-format adaptation of SmallRamsey/RamseySmall.lean, from Mayank Kejriwal's small-ramsey-lean,
   https://github.com/mayankkejriwal/small-ramsey-lean/tree/8b95565298eb8dc503310ae7ba4ee92bc1373f85
   MIT licence; see THIRD_PARTY_LICENSE. Original mathematical content retained. -/
/-
  More small Ramsey numbers, proved in Lean:

      R(3,4) = 9,    R(4,4) = 18,    R(3,3,3) = 17.

  The method is the same in each case.
  * Upper bound: a counting argument at one vertex, which reduces the problem
    to a smaller Ramsey number already proved.
  * Lower bound: one explicit colouring, checked exhaustively by Lean.

  This file builds on `SmallRamsey/Ramsey.lean`, which defines `RamseyProp`
  and `ramsey` and proves R(3,3) = 6.
-/

open SimpleGraph Finset

/-! ## General tools -/

/-- To pin down a Ramsey number it is enough to show the property holds at
`n + 1` and fails at `n`. -/
lemma ramsey_eq {s t n : ℕ} (h : RamseyProp s t (n + 1)) (h' : ¬ RamseyProp s t n) :
    ramsey s t = n + 1 := by
  unfold ramsey
  apply le_antisymm
  · exact Nat.sInf_le h
  · apply le_csInf ⟨n + 1, h⟩
    intro m hm
    by_contra hlt
    exact h' (RamseyProp.mono hm (by omega))

/-- Swapping the two colours. -/
lemma RamseyProp.symm {s t n : ℕ} (h : RamseyProp s t n) : RamseyProp t s n := by
  intro G
  have := h Gᶜ
  rw [compl_compl] at this
  exact this.symm

/-- A red clique among some of the vertices is a red clique. -/
lemma not_cliqueFree_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f).CliqueFree k) : ¬ G.CliqueFree k :=
  fun hG => h (hG.comap ⟨⟨(Embedding.comap f G).toHom, f.injective⟩⟩)

/-- A blue clique among some of the vertices is a blue clique. -/
lemma not_cliqueFree_compl_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) {k : ℕ}
    (h : ¬ (G.comap f)ᶜ.CliqueFree k) : ¬ Gᶜ.CliqueFree k := by
  refine fun hG => h (hG.comap ⟨⟨⟨f, ?_⟩, f.injective⟩⟩)
  intro a b hab
  simpa [compl_adj] using hab

/-- The Ramsey property transfers from `Fin n` to any vertex set with at
least `n` elements. -/
lemma RamseyProp.of_card {s t n : ℕ} (h : RamseyProp s t n) {V : Type*} [Fintype V]
    (hV : n ≤ Fintype.card V) (G : SimpleGraph V) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree t := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  rcases h (G.comap f) with h1 | h1
  · exact Or.inl (not_cliqueFree_of_comap f G h1)
  · exact Or.inr (not_cliqueFree_compl_of_comap f G h1)

/-- If all the vertices in the image of `f` are red neighbours of `v`, a red
`k`-clique among them extends, by adding `v`, to a red `(k+1)`-clique. -/
lemma not_cliqueFree_succ_of_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V) (v : V)
    (hf : ∀ w, G.Adj v (f w)) {k : ℕ} (h : ¬ (G.comap f).CliqueFree k) :
    ¬ G.CliqueFree (k + 1) := by
  classical
  unfold CliqueFree at h ⊢
  push Not at h ⊢
  obtain ⟨S, hS⟩ := h
  refine ⟨insert v (S.map f), IsNClique.insert ?_ ?_⟩
  · rw [isNClique_iff]
    refine ⟨?_, by rw [card_map]; exact hS.card_eq⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hS.isClique hx' hy' (fun e => hxy (by rw [e]))
  · intro b hb
    obtain ⟨w, -, rfl⟩ := mem_map.1 hb
    exact hf w

/-- **The key step (red version).** Suppose `a` vertices force a red
`s`-clique or a blue `t`-clique. If a vertex `v` has at least `a` red
neighbours, then the whole graph has a red `(s+1)`-clique or a blue
`t`-clique: look only at the red neighbours of `v`. -/
lemma step_red {V : Type*} (G : SimpleGraph V) {s t a : ℕ} (ha : RamseyProp s t a)
    (v : V) [Fintype (G.neighborSet v)] (hv : a ≤ G.degree v) :
    ¬ G.CliqueFree (s + 1) ∨ ¬ Gᶜ.CliqueFree t := by
  -- `f` is the inclusion of the red neighbours of `v` into `V`
  let f : {x // x ∈ G.neighborFinset v} ↪ V := Function.Embedding.subtype _
  have hcard : a ≤ Fintype.card {x // x ∈ G.neighborFinset v} := by
    rw [Fintype.card_coe]; exact hv
  rcases ha.of_card hcard (G.comap f) with h1 | h1
  · left
    exact not_cliqueFree_succ_of_comap f G v
      (fun w => (mem_neighborFinset G v w.1).1 w.2) h1
  · right
    exact not_cliqueFree_compl_of_comap f G h1

/-- **The key step (blue version)**: the same with the colours swapped. -/
lemma step_blue {V : Type*} (G : SimpleGraph V) {s t b : ℕ} (hb : RamseyProp s t b)
    (v : V) [Fintype (Gᶜ.neighborSet v)] (hv : b ≤ Gᶜ.degree v) :
    ¬ G.CliqueFree s ∨ ¬ Gᶜ.CliqueFree (t + 1) := by
  have := step_red Gᶜ hb.symm v hv
  rw [compl_compl] at this
  exact this.symm

/-- `R(2,t) ≤ t`: with `t` vertices, either there is a red edge, or every
edge is blue and all `t` vertices form a blue clique. -/
lemma ramseyProp_two (t : ℕ) : RamseyProp 2 t t := by
  intro G
  by_cases h : G.CliqueFree 2
  · right
    rw [cliqueFree_two] at h
    subst h
    rw [compl_bot]
    exact (not_cliqueFree_iff_top_isContained t).2 (IsContained.refl _)
  · exact Or.inl h

/-! ## Tools for the lower bounds -/

/-- No four mutually adjacent vertices means no 4-clique. -/
lemma cliqueFree_four_of {V : Type*} {G : SimpleGraph V}
    (h : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) :
    G.CliqueFree 4 := by
  by_contra hc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).1 hc
  have key : ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) :=
    fun i j hij => f.toHom.map_adj hij
  exact h ⟨f 0, f 1, f 2, f 3, key _ _ (by decide), key _ _ (by decide),
    key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩

/-- A *circulant* graph on `n` vertices arranged in a circle: `i` and `j` are
adjacent when the step from one to the other, going round the circle, is one
of the distances listed in `D`. -/
def circulant (n : ℕ) (D : List ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + n - j.val) % n ∈ D ∨ (j.val + n - i.val) % n ∈ D)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (D : List ℕ) : DecidableRel (circulant n D).Adj := fun i j => by
  unfold circulant; infer_instance

/-! ## R(3,4) = 9 -/

/-- Upper bound. Take any vertex `v` among 9; it has 8 other vertices.
* 4 or more red neighbours: among them a red edge (red triangle with `v`) or
  a blue 4-clique.
* 6 or more blue neighbours: among them a red triangle or a blue triangle
  (blue 4-clique with `v`), by R(3,3) = 6.
* Otherwise every vertex has exactly 3 red neighbours. But then the red
  degrees add up to 9 × 3 = 27, which is odd, while a sum of degrees is always
  twice the number of edges. Contradiction. -/
theorem ramseyProp_3_4_9 : RamseyProp 3 4 9 := by
  intro G
  classical
  by_contra hcon
  have hall : ∀ v, G.degree v = 3 := by
    intro v
    have hdeg : Gᶜ.degree v = 9 - 1 - G.degree v := by simpa using G.degree_compl v
    have hlt : G.degree v < 9 := by simpa using G.degree_lt_card_verts v
    have h4 : ¬ 4 ≤ G.degree v := fun h => hcon (step_red G (ramseyProp_two 4) v h)
    have h6 : ¬ 6 ≤ Gᶜ.degree v := fun h => hcon (step_blue G ramseyProp_3_3_6 v h)
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

-- General Ramsey recurrence from the MIT-licensed RamseySearch.lean.
/-- **The basic recurrence**, `R(s+1, t+1) ≤ R(s, t+1) + R(s+1, t)`.
A vertex among `a + b` has `a + b - 1` others, so it has at least `a` red
neighbours or at least `b` blue ones. -/
theorem RamseyProp.add {s t a b : ℕ} (ha : RamseyProp s (t + 1) a)
    (hb : RamseyProp (s + 1) t b) (hpos : 0 < a + b) :
    RamseyProp (s + 1) (t + 1) (a + b) := by
  intro G
  classical
  let v : Fin (a + b) := ⟨0, hpos⟩
  have hdeg : Gᶜ.degree v = a + b - 1 - G.degree v := by simpa using G.degree_compl v
  have hlt : G.degree v < a + b := by simpa using G.degree_lt_card_verts v
  have hcases : a ≤ G.degree v ∨ b ≤ Gᶜ.degree v := by omega
  rcases hcases with h | h
  · exact step_red G ha v h
  · exact step_blue G hb v h


/-
Common prerequisites L1–L4, NOT the new completions.
Adapted from Mayank Kejriwal, SmallRamsey/RamseyR36.lean, commit 8b95565298eb8dc503310ae7ba4ee92bc1373f85, MIT licence.
Only Steps 1–3 and the neighbourhood double counting part of Step 4 are reused.
Importing RamseySearch (not RamseyR36) avoids importing the existing R(3,6) theorem.
The five-regularity proof is the upstream equivalent reduction, not yet a line-by-line
formalization of Paper I L2. See THIRD_PARTY_LICENSE.
-/

open SimpleGraph Finset
namespace R36Paper

theorem ramseyProp_3_5_14 : RamseyProp 3 5 14 :=
  (ramseyProp_two 5).add ramseyProp_3_4_9 (by decide)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A hypothetical counterexample: no triangle, and no 6 mutually
non-adjacent vertices. -/
structure Good (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c
  ind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 5

omit [Fintype V] [DecidableRel G.Adj] in
lemma good_of_not (hG : ¬ (¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6)) : Good G := by
  have h3 : G.CliqueFree 3 := by
    by_contra h; exact hG (Or.inl h)
  have h6 : Gᶜ.CliqueFree 6 := by
    by_contra h; exact hG (Or.inr h)
  constructor
  · intro a b c hab hac hbc
    exact (exists_triangle_iff.2 ⟨a, b, c, hab, hac, hbc⟩) h3
  · intro S hS
    by_contra hlt
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
    refine h6 T ⟨?_, hTc⟩
    intro a ha b hb hab
    rw [compl_adj]
    exact ⟨hab, hS a (hTS (mem_coe.1 ha)) b (hTS (mem_coe.1 hb))⟩

/-! ### Tools for building sets of mutually non-adjacent vertices -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_insert {S : Finset V} {x : V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hx : ∀ a ∈ S, ¬ G.Adj x a) : ∀ a ∈ insert x S, ∀ b ∈ insert x S, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]; exact G.irrefl
  · rw [ha]; exact hx b hb
  · rw [hb]; exact fun e => hx a ha e.symm
  · exact hS a ha b hb

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_union {S T : Finset V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) (hST : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b) :
    ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_union] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hS a ha b hb
  · exact hST a ha b hb
  · exact fun e => hST b hb a ha e.symm
  · exact hT a ha b hb

/-- In a triangle-free graph, a Ramsey bound `R(3,t) ≤ n` produces `t`
mutually non-adjacent vertices inside any set of `n` vertices. -/
lemma exists_indep (h : Good G) {t n : ℕ} (hR : RamseyProp 3 t n) (S : Finset V)
    (hS : n ≤ S.card) :
    ∃ I ⊆ S, I.card = t ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  let f : {x // x ∈ S} ↪ V := Function.Embedding.subtype _
  have hcard : n ≤ Fintype.card {x // x ∈ S} := by rw [Fintype.card_coe]; exact hS
  rcases hR.of_card hcard (G.comap f) with h1 | h1
  · exfalso
    rw [exists_triangle_iff] at h1
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h1
    exact h.tri hab hac hbc
  · unfold CliqueFree at h1
    push Not at h1
    obtain ⟨I', hI'⟩ := h1
    refine ⟨I'.map f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · rw [card_map]; exact hI'.card_eq
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      by_cases e : a' = b'
      · rw [e] at hab; exact G.irrefl hab
      · have := hI'.isClique (mem_coe.2 ha') (mem_coe.2 hb') e
        rw [compl_adj] at this
        exact this.2 hab

/-! ### Step 1: every vertex has 4 or 5 neighbours -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma nb_indep (h : Good G) (v : V) [Fintype (G.neighborSet v)] :
    ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b :=
  fun _ ha _ hb => h.tri ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb)

lemma deg_le (h : Good G) (v : V) : (G.neighborFinset v).card ≤ 5 :=
  h.ind _ (nb_indep h v)

/-- The non-neighbours of `v` (other than `v` itself). -/
def Q (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)

lemma mem_Q {v x : V} : x ∈ Q G v ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [Q]

lemma card_Q (v : V) : (Q G v).card + (G.neighborFinset v).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ ¬ G.Adj v x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ ¬ G.Adj v x))) = insert v (G.neighborFinset v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
    tauto
  have h3 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
    card_insert_of_notMem (by simp)
  rw [h2, h3, card_univ] at h1
  unfold Q
  omega

lemma four_le_deg (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    4 ≤ (G.neighborFinset v).card := by
  by_contra hlt
  have hQ : 14 ≤ (Q G v).card := by
    have := card_Q (G := G) v
    omega
  obtain ⟨I, hIQ, hIc, hI⟩ := exists_indep h ramseyProp_3_5_14 (Q G v) hQ
  have hv : v ∉ I := fun hv => (mem_Q.1 (hIQ hv)).1 rfl
  have := h.ind (insert v I) (indep_insert hI (fun a ha => (mem_Q.1 (hIQ ha)).2))
  rw [card_insert_of_notMem hv, hIc] at this
  omega

/-! ### Step 2: non-adjacent vertices have at least 8 neighbours between them -/

lemma eight_le_union (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) : 8 ≤ (G.neighborFinset v ∪ G.neighborFinset w).card := by
  by_contra hlt
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x))) ⊆
      insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w)) := by
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_neighborFinset]
    tauto
  have h3 := card_le_card h2
  have h4 := card_insert_le v (insert w (G.neighborFinset v ∪ G.neighborFinset w))
  have h5 := card_insert_le w (G.neighborFinset v ∪ G.neighborFinset w)
  rw [card_univ, hV] at h1
  have hC : 9 ≤ (univ.filter (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)).card := by
    omega
  obtain ⟨I, hIC, hIc, hI⟩ := exists_indep h ramseyProp_3_4_9 _ hC
  have hm : ∀ x ∈ I, x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x := fun x hx => by
    simpa using hIC hx
  have hw : w ∉ I := fun hw => (hm w hw).2.1 rfl
  have hv : v ∉ insert w I := by
    rw [mem_insert]
    rintro (e | e)
    · exact hvw e
    · exact (hm v e).1 rfl
  have := h.ind (insert v (insert w I))
    (indep_insert (indep_insert hI (fun a ha => (hm a ha).2.2.2)) (fun a ha => by
      rw [mem_insert] at ha
      rcases ha with ha | ha
      · rw [ha]; exact hadj
      · exact (hm a ha).2.2.1))
  rw [card_insert_of_notMem hv, card_insert_of_notMem hw, hIc] at this
  omega

/-! ### Step 3: every vertex has exactly 5 neighbours -/

lemma deg_eq (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    (G.neighborFinset v).card = 5 := by
  have h4 := four_le_deg h hV v
  have h5 := deg_le h v
  by_contra hne
  obtain ⟨u, hu⟩ : (G.neighborFinset v).Nonempty := card_pos.1 (by omega)
  have huv : G.Adj v u := (mem_neighborFinset _ _ _).1 hu
  have hBc : 3 ≤ ((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm)]
    have := four_le_deg h hV u
    omega
  -- a neighbour `b ≠ v` of `u` is adjacent to no other neighbour of `v`
  have key : ∀ a ∈ (G.neighborFinset v).erase u, ∀ b ∈ (G.neighborFinset u).erase v,
      ¬ G.Adj a b := by
    intro u' hu' b hb hadj
    rw [mem_erase, mem_neighborFinset] at hb hu'
    have hvb : ¬ G.Adj v b := fun e => h.tri huv.symm hb.2 e
    have h8 := eight_le_union h hV (Ne.symm hb.1) hvb
    have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset b)
    have h5b := deg_le h b
    have h2 : 1 < (G.neighborFinset v ∩ G.neighborFinset b).card := by
      rw [one_lt_card]
      refine ⟨u, ?_, u', ?_, Ne.symm hu'.1⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨huv, hb.2.symm⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨hu'.2, hadj.symm⟩
    omega
  have hdisj : Disjoint ((G.neighborFinset v).erase u) ((G.neighborFinset u).erase v) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    rw [mem_erase, mem_neighborFinset] at ha ha'
    exact h.tri huv ha.2 ha'.2
  have := h.ind ((G.neighborFinset v).erase u ∪ (G.neighborFinset u).erase v)
    (indep_union
      (fun a ha b hb => nb_indep h v a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (fun a ha b hb => nb_indep h u a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      key)
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hu] at this
  omega

/-- Two distinct non-adjacent vertices have 1 or 2 common neighbours. -/
lemma codeg (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) :
    1 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card ∧
      (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2 := by
  have h8 := eight_le_union h hV hvw hadj
  have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have hv := deg_eq h hV v
  have hw := deg_eq h hV w
  refine ⟨?_, by omega⟩
  by_contra h0
  have hempty : G.neighborFinset v ∩ G.neighborFinset w = ∅ := card_eq_zero.1 (by omega)
  have hwv : w ∉ G.neighborFinset v := by rw [mem_neighborFinset]; exact hadj
  have := h.ind (insert w (G.neighborFinset v)) (indep_insert (nb_indep h v) (fun a ha e => by
    have : a ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨(mem_neighborFinset _ _ _).1 ha, e⟩
    rw [hempty] at this
    exact notMem_empty a this))
  rw [card_insert_of_notMem hwv, hv] at this
  omega



/-- The neighbours of `v` that are adjacent to `w`. -/
def R (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => G.Adj u w)

lemma mem_R {v w u : V} : u ∈ R G v w ↔ G.Adj v u ∧ G.Adj u w := by
  simp [R]

lemma R_eq_inter (v w : V) : R G v w = G.neighborFinset v ∩ G.neighborFinset w := by
  ext u
  rw [mem_R, mem_inter, mem_neighborFinset, mem_neighborFinset]
  exact ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩

lemma card_R (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hw : w ∈ Q G v) :
    1 ≤ (R G v w).card ∧ (R G v w).card ≤ 2 := by
  rw [R_eq_inter]
  exact codeg h hV (Ne.symm (mem_Q.1 hw).1) (mem_Q.1 hw).2


/-- The non-neighbours of `v` that are adjacent to `u`. -/
def Bq (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  (Q G v).filter (fun b => G.Adj u b)

lemma mem_Bq {v u b : V} : b ∈ Bq G v u ↔ b ∈ Q G v ∧ G.Adj u b := by
  simp [Bq]

lemma card_Bq (h : Good G) (hV : Fintype.card V = 18) {v u : V} (hu : G.Adj v u) :
    (Bq G v u).card = 4 := by
  have h1 : Bq G v u = (G.neighborFinset u).erase v := by
    ext b
    rw [mem_Bq, mem_Q, mem_erase, mem_neighborFinset]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, fun e => h.tri hu.symm hh.2 e⟩, hh.2⟩⟩
  rw [h1, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hu.symm), deg_eq h hV u]


/-- L4: every root has exactly four non-neighbours of codegree one. -/
lemma card_unique_common (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    ((Q G v).filter (fun w => (R G v w).card = 1)).card = 4 := by
  -- double counting of the edges between neighbours and non-neighbours of v
  have hsum : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = ∑ w ∈ Q G v, (R G v w).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have hL : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = 20 := by
    rw [sum_congr rfl (fun u hu => card_Bq h hV ((mem_neighborFinset _ _ _).1 hu)),
      sum_const, deg_eq h hV v]
    rfl
  have hQ : (Q G v).card = 12 := by
    have := card_Q (G := G) v
    have := deg_eq h hV v
    omega
  have hsplit := sum_filter_add_sum_filter_not (Q G v) (fun w => (R G v w).card = 1)
    (fun w => (R G v w).card)
  have hcards := card_filter_add_card_filter_not (s := Q G v) (fun w => (R G v w).card = 1)
  have h1 : ∑ w ∈ (Q G v).filter (fun w => (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => (R G v w).card = 1)).card := by
    rw [sum_congr rfl (fun w hw => (mem_filter.1 hw).2), sum_const, smul_eq_mul, mul_one]
  have h2 : ∑ w ∈ (Q G v).filter (fun w => ¬ (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => ¬ (R G v w).card = 1)).card * 2 := by
    rw [sum_congr rfl (fun w hw => (by
      have := card_R h hV (mem_filter.1 hw).1
      have := (mem_filter.1 hw).2
      omega : (R G v w).card = 2)), sum_const, smul_eq_mul]
  have hQ1 : ((Q G v).filter (fun w => (R G v w).card = 1)).card = 4 := by
    rw [h1, h2, ← hsum, hL] at hsplit
    omega
  exact hQ1

lemma exists_unique_common (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ (G.neighborFinset v ∩ G.neighborFinset w).card = 1 := by
  have hc := card_unique_common h hV v
  obtain ⟨w, hw⟩ : ((Q G v).filter (fun w => (R G v w).card = 1)).Nonempty :=
    card_pos.1 (by omega)
  obtain ⟨hwQ, hwR⟩ := mem_filter.1 hw
  rw [R_eq_inter] at hwR
  exact ⟨w, (mem_Q.1 hwQ).1, (mem_Q.1 hwQ).2, hwR⟩

end R36Paper

open SimpleGraph Finset
namespace R36Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- M1: if two independent blocks of size four are disjoint, at most one
vertex of the second block can have no red attachment to the first. -/
lemma unmatched_le_one (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b) :
    (D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d)).card ≤ 1 := by
  classical
  let U := D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d)
  have hsub : U ⊆ D := filter_subset _ _
  have hdisj : Disjoint C U := hCD.mono_right hsub
  have hI := h.ind (C ∪ U) (indep_union hiC
    (fun x hx y hy => hiD x (hsub hx) y (hsub hy))
    (fun c hc d hd => (mem_filter.1 hd).2 c hc))
  rw [card_union_of_disjoint hdisj, hC] at hI
  change U.card ≤ 1
  omega

/-- M1: with a known unmatched vertex, exactly three vertices in the second
block have red attachments. This is the cardinal part of the three-matching. -/
lemma matched_card_three (h : Good G) (C D : Finset V)
    (hC : C.card = 4) (hD : D.card = 4) (hCD : Disjoint C D)
    (hiC : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b)
    (hiD : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b)
    (z : V) (hz : z ∈ D) (hzC : ∀ c ∈ C, ¬ G.Adj c z) :
    (D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))).card = 3 := by
  classical
  have hU := unmatched_le_one h C D hC hCD hiC hiD
  have hzU : z ∈ D.filter (fun d => ∀ c ∈ C, ¬ G.Adj c d) :=
    mem_filter.2 ⟨hz, hzC⟩
  have hpos := card_pos.2 ⟨z, hzU⟩
  have hsum := card_filter_add_card_filter_not (s := D)
    (fun d => ∀ c ∈ C, ¬ G.Adj c d)
  omega

/-- M2: picking one endpoint from each of three matching edges, all black
to w, gives an independent triple. The hypotheses encode the matching and
the two independent blocks, not the sought Ramsey bound. -/
lemma matching_transversal (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i)) (w : V) :
    ∃ S : Finset V, S.card = 3 ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
      (∀ x ∈ S, ¬ G.Adj w x) ∧
      (∀ x ∈ S, (∃ i, x = c i) ∨ (∃ i, x = d i)) := by
  classical
  let f : Fin 3 → V := fun i => if G.Adj w (c i) then d i else c i
  have hinj : Function.Injective f := by
    intro i j e
    by_cases hi : G.Adj w (c i) <;> by_cases hj : G.Adj w (c j)
    · exact hd (by simpa [f, hi, hj] using e)
    · have e' : d i = c j := by simpa [f, hi, hj] using e
      exact False.elim (hcd j i e'.symm)
    · have e' : c i = d j := by simpa [f, hi, hj] using e
      exact False.elim (hcd i j e')
    · exact hc (by simpa [f, hi, hj] using e)
  have hblack : ∀ i, ¬ G.Adj w (f i) := by
    intro i
    by_cases hi : G.Adj w (c i)
    · simpa [f, hi] using (fun he : G.Adj w (d i) => h.tri hi he (hmatch i))
    · simp [f, hi]
  have hind : ∀ i j, ¬ G.Adj (f i) (f j) := by
    intro i j
    by_cases e : i = j
    · subst j
      exact G.irrefl
    by_cases hi : G.Adj w (c i) <;> by_cases hj : G.Adj w (c j)
    · simpa [f, hi, hj] using hdd i j
    · simpa [f, hi, hj] using (fun he : G.Adj (d i) (c j) => hcross j i (fun hji => e hji.symm) he.symm)
    · simpa [f, hi, hj] using hcross i j e
    · simpa [f, hi, hj] using hcc i j
  refine ⟨univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simp
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    exact hind i j
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact hblack i
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    by_cases hi : G.Adj w (c i)
    · exact Or.inr ⟨i, by simp [f, hi]⟩
    · exact Or.inl ⟨i, by simp [f, hi]⟩

/-- M2, first branch: independent triple plus three distinct black vertices. -/
lemma six_from_triple (h : Good G) (S : Finset V) (hS : S.card = 3)
    (hI : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (a z w : V)
    (ha : a ∉ S) (hz : z ∉ S) (hw : w ∉ S)
    (haz : a ≠ z) (haw : a ≠ w) (hzw : z ≠ w)
    (haS : ∀ x ∈ S, ¬ G.Adj a x)
    (hzS : ∀ x ∈ S, ¬ G.Adj z x)
    (hwS : ∀ x ∈ S, ¬ G.Adj w x)
    (hazB : ¬ G.Adj a z) (hawB : ¬ G.Adj a w) (hzwB : ¬ G.Adj z w) : False := by
  classical
  have hz' : z ∉ insert w S := by simp [hzw, hz]
  have ha' : a ∉ insert z (insert w S) := by simp [haz, haw, ha]
  have h1 := indep_insert hI hwS
  have h2 : ∀ x ∈ insert w S, ¬ G.Adj z x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hzwB
    · exact hzS x hx
  have h3 : ∀ x ∈ insert z (insert w S), ¬ G.Adj a x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hazB
    rcases mem_insert.1 hx with rfl | hx
    · exact hawB
    · exact haS x hx
  have hbad := h.ind _ (indep_insert (indep_insert h1 h2) h3)
  rw [card_insert_of_notMem ha', card_insert_of_notMem hz', card_insert_of_notMem hw, hS] at hbad
  omega

/-- M2, final branch: the four black neighbours of a are all red to z and
v is red to z. Triangle-freeness makes T ∪ {v} independent, and a completes six. -/
lemma matching_final_branch (h : Good G) (T : Finset V)
    (hT : T.card = 4) (a v z : V) (ha : a ∉ T) (hv : v ∉ T)
    (hav : a ≠ v) (hvz : G.Adj z v)
    (hzT : ∀ t ∈ T, G.Adj z t) (haT : ∀ t ∈ T, ¬ G.Adj a t)
    (havB : ¬ G.Adj a v) : False := by
  classical
  have hI : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hzT x hx) (hzT y hy)
  have hvT : ∀ x ∈ T, ¬ G.Adj v x := fun x hx => h.tri hvz (hzT x hx)
  have ha' : a ∉ insert v T := by simp [hav, ha]
  have haT' : ∀ x ∈ insert v T, ¬ G.Adj a x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact havB
    · exact haT x hx
  have hbad := h.ind _ (indep_insert (indep_insert hI hvT) haT')
  rw [card_insert_of_notMem ha', card_insert_of_notMem hv, hT] at hbad
  omega


/-- M1, graph-level cross-edge uniqueness. Applied with the roots reversed,
this proves that all red edges between the two black four-cliques form a matching. -/
lemma cross_at_most_one (h : Good G) (hV : Fintype.card V = 18)
    {u v b c₁ c₂ : V} (huv : G.Adj u v)
    (hb : b ∈ (G.neighborFinset v).erase u)
    (hc₁ : c₁ ∈ (G.neighborFinset u).erase v)
    (hc₂ : c₂ ∈ (G.neighborFinset u).erase v)
    (he₁ : G.Adj b c₁) (he₂ : G.Adj b c₂) : c₁ = c₂ := by
  classical
  rw [mem_erase, mem_neighborFinset] at hb hc₁ hc₂
  by_contra hne
  have hblack : ¬ G.Adj u b := h.tri huv.symm hb.2
  have hcodeg := (codeg h hV hb.1.symm hblack).2
  have hS : ({v, c₁, c₂} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ⟨huv, hb.2.symm⟩
    · exact ⟨hc₁.2, he₁⟩
    · exact ⟨hc₂.2, he₂⟩
  have hv : v ∉ ({c₁, c₂} : Finset V) := by simp [Ne.symm hc₁.1, Ne.symm hc₂.1]
  have hcard : ({v, c₁, c₂} : Finset V).card = 3 := by
    rw [card_insert_of_notMem hv, card_pair_eq_two_iff.2 hne]
  have hle := card_le_card hS
  omega

/-- M2, both branches combined: the normalised local configuration of Paper I
is impossible. All geometric assumptions are stated explicitly; the next step
is to derive them from the actual root edge and matching construction. -/
lemma matching_finish (h : Good G) (c d : Fin 3 → V)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hcd : ∀ i j, c i ≠ d j)
    (hcc : ∀ i j, ¬ G.Adj (c i) (c j))
    (hdd : ∀ i j, ¬ G.Adj (d i) (d j))
    (hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j))
    (hmatch : ∀ i, G.Adj (c i) (d i))
    (a z v : V) (T : Finset V) (hT : T.card = 4)
    (ha : a ∉ T) (hv : v ∉ T) (haz : a ≠ z) (hav : a ≠ v)
    (hvz : G.Adj z v) (hazB : ¬ G.Adj a z) (havB : ¬ G.Adj a v)
    (haT : ∀ w ∈ T, ¬ G.Adj a w)
    (haC : ∀ i, a ≠ c i ∧ a ≠ d i ∧ ¬ G.Adj a (c i) ∧ ¬ G.Adj a (d i))
    (hzC : ∀ i, z ≠ c i ∧ z ≠ d i ∧ ¬ G.Adj z (c i) ∧ ¬ G.Adj z (d i))
    (hsep : ∀ w ∈ T, w ≠ z ∧ ∀ i, w ≠ c i ∧ w ≠ d i) : False := by
  classical
  by_cases hzT : ∀ w ∈ T, G.Adj z w
  · exact matching_final_branch h T hT a v z ha hv hav hvz hzT haT havB
  · push Not at hzT
    obtain ⟨w, hw, hzwB⟩ := hzT
    obtain ⟨S, hS, hI, hwS, hmem⟩ :=
      matching_transversal h c d hc hd hcd hcc hdd hcross hmatch w
    have haS : a ∉ S := by
      intro hm
      rcases hmem a hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (haC i).1 hi
      · exact (haC i).2.1 hi
    have hzS : z ∉ S := by
      intro hm
      rcases hmem z hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (hzC i).1 hi
      · exact (hzC i).2.1 hi
    have hwNot : w ∉ S := by
      intro hm
      rcases hmem w hm with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ((hsep w hw).2 i).1 hi
      · exact ((hsep w hw).2 i).2 hi
    have haBlack : ∀ x ∈ S, ¬ G.Adj a x := by
      intro x hx
      rcases hmem x hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi]; exact (haC i).2.2.1
      · rw [hi]; exact (haC i).2.2.2
    have hzBlack : ∀ x ∈ S, ¬ G.Adj z x := by
      intro x hx
      rcases hmem x hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hi]; exact (hzC i).2.2.1
      · rw [hi]; exact (hzC i).2.2.2
    have haw : a ≠ w := fun e => ha (by simpa [e] using hw)
    exact six_from_triple h S hS hI a z w haS hzS hwNot haz haw (hsep w hw).1.symm
      haBlack hzBlack hwS hazB (haT w hw) hzwB


end R36Paper

open SimpleGraph Finset
namespace R36Paper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Paper I §3, intended end-to-end graph proof: the red-edge matching route.
No R(3,6) result is used as an input. This draft must pass CI before it is certified. -/
theorem no_good_matching (h : Good G) (hV : Fintype.card V = 18) (u : V) : False := by
  classical
  obtain ⟨z, hzu, huzB, hcode⟩ := exists_unique_common h hV u
  obtain ⟨v, hv⟩ := card_eq_one.1 hcode
  have hvN : v ∈ G.neighborFinset u ∩ G.neighborFinset z := by rw [hv]; simp
  obtain ⟨huv, hzv⟩ := mem_inter.1 hvN
  rw [mem_neighborFinset] at huv hzv
  have huvne : u ≠ v := by intro e; subst v; exact G.irrefl huv
  have hzvne : z ≠ v := by intro e; subst v; exact G.irrefl hzv
  let C := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  have hC : C.card = 4 := by
    dsimp [C]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv), deg_eq h hV u]
  have hD : D.card = 4 := by
    dsimp [D]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm), deg_eq h hV v]
  have hCm : ∀ x ∈ C, x ≠ v ∧ G.Adj u x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hDm : ∀ x ∈ D, x ≠ u ∧ G.Adj v x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hCI : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hCm x hx).2 (hCm y hy).2
  have hDI : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hDm x hx).2 (hDm y hy).2
  have hCD : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact h.tri huv (hCm x hx).2 (hDm x hy).2
  have hzD : z ∈ D := mem_erase.2 ⟨hzu, (mem_neighborFinset _ _ _).2 hzv.symm⟩
  have hzC : ∀ x ∈ C, ¬ G.Adj x z := by
    intro x hx he
    have hmem : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (hCm x hx).2, (mem_neighborFinset _ _ _).2 he.symm⟩
    rw [hv, mem_singleton] at hmem
    exact (hCm x hx).1 hmem
  let J := D.filter (fun d => ¬ (∀ c ∈ C, ¬ G.Adj c d))
  have hJ : J.card = 3 := matched_card_three h C D hC hD hCD hCI hDI z hzD hzC
  have hJsub : J ⊆ D := filter_subset _ _
  let B := {b // b ∈ J}
  have hBc : Fintype.card B = 3 := by
    dsimp [B]
    rw [Fintype.card_coe, hJ]
  let e : Fin 3 ≃ B := Fintype.equivOfCardEq (by simpa using hBc.symm)
  let d : Fin 3 → V := fun i => (e i).1
  have hdJ : ∀ i, d i ∈ J := fun i => (e i).2
  have hdD : ∀ i, d i ∈ D := fun i => hJsub (hdJ i)
  have hd : Function.Injective d := by
    intro i j he
    apply e.injective
    exact Subtype.ext he
  have hdAll : ∀ b ∈ J, ∃ i, d i = b := by
    intro b hb
    refine ⟨e.symm ⟨b, hb⟩, ?_⟩
    simp [d]
  have hex : ∀ i : Fin 3, ∃ c, c ∈ C ∧ G.Adj c (d i) := by
    intro i
    have hn := (mem_filter.1 (hdJ i)).2
    push Not at hn
    exact hn
  choose c hc using hex
  have hcIn : ∀ i, c i ∈ C := fun i => (hc i).1
  have hmatch : ∀ i, G.Adj (c i) (d i) := fun i => (hc i).2
  have hcInj : Function.Injective c := by
    intro i j he
    apply hd
    exact cross_at_most_one h hV huv.symm (hcIn i) (hdD i) (hdD j)
      (hmatch i) (by rw [he]; exact hmatch j)
  have hcross : ∀ i j, i ≠ j → ¬ G.Adj (c i) (d j) := by
    intro i j hne he
    exact hne (hd (cross_at_most_one h hV huv.symm (hcIn i) (hdD i) (hdD j) (hmatch i) he))
  have hcd : ∀ i j, c i ≠ d j := by
    intro i j he
    exact (Finset.disjoint_left.1 hCD) (hcIn i) (he.symm ▸ hdD j)
  let M := (univ : Finset (Fin 3)).image c
  have hM : M.card = 3 := by
    dsimp [M]
    rw [card_image_of_injective _ hcInj]
    simp
  have hMC : M ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact hcIn i
  have hleft := card_sdiff_add_card_eq_card hMC
  obtain ⟨a, ha⟩ : (C \ M).Nonempty := card_pos.1 (by omega)
  have haC : a ∈ C := (mem_sdiff.1 ha).1
  have haM : a ∉ M := (mem_sdiff.1 ha).2
  have hac : ∀ i, a ≠ c i := by
    intro i he
    apply haM
    exact mem_image.2 ⟨i, mem_univ i, he.symm⟩
  have haD : ∀ b ∈ D, ¬ G.Adj a b := by
    intro b hb he
    have hbJ : b ∈ J := mem_filter.2 ⟨hb, fun hnone => hnone a haC he⟩
    obtain ⟨i, hi⟩ := hdAll b hbJ
    have had : G.Adj (d i) a := by rw [hi]; exact he.symm
    have heq := cross_at_most_one h hV huv (hdD i) (hcIn i) haC (hmatch i).symm had
    exact hac i heq.symm
  have haU : G.Adj u a := (hCm a haC).2
  have hazB : ¬ G.Adj a z := haD z hzD
  have haz : a ≠ z := by
    intro he
    exact (Finset.disjoint_left.1 hCD) haC (he.symm ▸ hzD)
  have havB : ¬ G.Adj a v := h.tri haU huv
  have hav : a ≠ v := (hCm a haC).1
  have huC : u ∉ C := fun hx => G.irrefl (hCm u hx).2
  have huD : u ∉ D := fun hx => (hDm u hx).1 rfl
  have hvC : v ∉ C := fun hx => (hCm v hx).1 rfl
  have hvD : v ∉ D := fun hx => G.irrefl (hDm v hx).2
  have hvU : v ∉ C ∪ D := by simp [hvC, hvD]
  have huU : u ∉ insert v (C ∪ D) := by simp [huvne, huC, huD]
  let K := insert u (insert v (C ∪ D))
  have hK : K.card = 10 := by
    dsimp [K]
    rw [card_insert_of_notMem huU, card_insert_of_notMem hvU, card_union_of_disjoint hCD, hC, hD]
  let W := (univ : Finset V) \ K
  have hW : W.card = 8 := by
    have h0 := card_sdiff_add_card_eq_card (show K ⊆ (univ : Finset V) from subset_univ _)
    rw [card_univ, hV, hK] at h0
    change W.card + 10 = 18 at h0
    omega
  have hWsep : ∀ w ∈ W, w ≠ u ∧ w ≠ v ∧ w ∉ C ∧ w ∉ D := by
    intro w hw
    have hn : w ∉ K := (mem_sdiff.1 hw).2
    simpa [K, mem_insert, mem_union, not_or] using hn
  let A := (G.neighborFinset a).erase u
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 haU.symm), deg_eq h hV a]
  have hAW : A ⊆ W := by
    intro x hx
    have hx' := mem_erase.1 hx
    have hax : G.Adj a x := (mem_neighborFinset _ _ _).1 hx'.2
    have hxv : x ≠ v := fun e => havB (by rw [← e]; exact hax)
    have hxC : x ∉ C := fun hmem => hCI a haC x hmem hax
    have hxD : x ∉ D := fun hmem => haD x hmem hax
    exact mem_sdiff.2 ⟨mem_univ _, by simp [K, hx'.1, hxv, hxC, hxD]⟩
  let T := W \ A
  have hT : T.card = 4 := by
    have h0 := card_sdiff_add_card_eq_card hAW
    change T.card + A.card = W.card at h0
    omega
  have hTW : T ⊆ W := sdiff_subset
  have haT : a ∉ T := fun hm => (hWsep a (hTW hm)).2.2.1 haC
  have hvT : v ∉ T := fun hm => (hWsep v (hTW hm)).2.1 rfl
  have haTB : ∀ w ∈ T, ¬ G.Adj a w := by
    intro w hw he
    exact (mem_sdiff.1 hw).2 (mem_erase.2 ⟨(hWsep w (hTW hw)).1, (mem_neighborFinset _ _ _).2 he⟩)
  have hznotJ : z ∉ J := fun hm => (mem_filter.1 hm).2 hzC
  refine matching_finish h c d hcInj hd hcd
    (fun i j => hCI _ (hcIn i) _ (hcIn j))
    (fun i j => hDI _ (hdD i) _ (hdD j)) hcross hmatch
    a z v T hT haT hvT haz hav hzv hazB havB haTB ?_ ?_ ?_
  · intro i
    refine ⟨hac i, ?_, hCI a haC _ (hcIn i), haD _ (hdD i)⟩
    intro he
    exact (Finset.disjoint_left.1 hCD) haC (he.symm ▸ hdD i)
  · intro i
    refine ⟨?_, ?_, ?_, hDI z hzD _ (hdD i)⟩
    · intro he; exact (Finset.disjoint_left.1 hCD) (hcIn i) (he ▸ hzD)
    · intro he; exact hznotJ (he.symm ▸ hdJ i)
    · exact fun he => hzC _ (hcIn i) he.symm
  · intro w hw
    obtain ⟨_, _, hWC, hWD⟩ := hWsep w (hTW hw)
    exact ⟨fun e => hWD (e.symm ▸ hzD),
      fun i => ⟨fun e => hWC (e.symm ▸ hcIn i), fun e => hWD (e.symm ▸ hdD i)⟩⟩

/-- Final route-M statement, once this file passes kernel checking. -/
theorem upper_matching : RamseyProp 3 6 18 := by
  intro G
  classical
  by_contra h
  have hg : Good G := good_of_not h
  exact no_good_matching hg (by simp) (0 : Fin 18)

end R36Paper

theorem solution : ∀ G : SimpleGraph (Fin 18), ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 6 := by
  exact R36Paper.upper_matching
