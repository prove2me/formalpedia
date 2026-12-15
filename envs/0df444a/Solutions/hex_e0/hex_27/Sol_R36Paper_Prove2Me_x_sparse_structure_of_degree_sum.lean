-- Prove2me | solution 1 for R36Paper.Prove2Me.x_sparse_structure_of_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-15T13:01:13.021578+00:00
-- url     : https://prove2.me/submissions/757be464-87c3-492f-ac60-f10fdb2cab0b

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good
import Definitions.hex_e1.hex_d4.Def_R36Paper_Prove2Me_blockLabel
import Definitions.hex_f6.hex_81.Def_R36Paper_Prove2Me_XSparse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph Finset
open scoped BigOperators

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

/-- X2: the same singleton target in a black four-clique cannot be shared
by two different remainder vertices. Their common red neighbour makes them
black to one another; the other three vertices of the block and the opposite
root complete a forbidden black six-clique. -/
lemma singleton_target_injective (h : Good G) (B : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (s t x z : V) (hx : x ∈ B)
    (hsB : s ∉ B) (htB : t ∉ B) (hzB : z ∉ B)
    (hst : s ≠ t) (hsz : s ≠ z) (htz : t ≠ z)
    (hsx : G.Adj s x) (htx : G.Adj t x)
    (hs : ∀ y ∈ B.erase x, ¬ G.Adj s y)
    (ht : ∀ y ∈ B.erase x, ¬ G.Adj t y)
    (hz : ∀ y ∈ B.erase x, ¬ G.Adj z y)
    (hszB : ¬ G.Adj s z) (htzB : ¬ G.Adj t z) : False := by
  classical
  let C := B.erase x
  have hC : C.card = 3 := by
    dsimp [C]
    rw [card_erase_of_mem hx, hB]
  have hsub : C ⊆ B := erase_subset _ _
  have hCI : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b :=
    fun a ha b hb => hBI a (hsub ha) b (hsub hb)
  have hstB : ¬ G.Adj s t := h.tri hsx.symm htx.symm
  have hzC : z ∉ C := fun hmem => hzB (hsub hmem)
  have htC : t ∉ insert z C := by
    simp only [mem_insert, not_or]
    exact ⟨htz, fun hmem => htB (hsub hmem)⟩
  have hsC : s ∉ insert t (insert z C) := by
    simp only [mem_insert, not_or]
    exact ⟨hst, hsz, fun hmem => hsB (hsub hmem)⟩
  have h1 := indep_insert hCI hz
  have htC' : ∀ y ∈ insert z C, ¬ G.Adj t y := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact htzB
    · exact ht y hy
  have hsC' : ∀ y ∈ insert t (insert z C), ¬ G.Adj s y := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hstB
    rcases mem_insert.1 hy with rfl | hy
    · exact hszB
    · exact hs y hy
  have hbad := h.ind _ (indep_insert (indep_insert h1 htC') hsC')
  rw [card_insert_of_notMem hsC, card_insert_of_notMem htC, card_insert_of_notMem hzC, hC] at hbad
  omega

/-- X2: the indicator for a one-element component of a neighbourhood label. -/
def singletonCount (p q : ℕ) : ℕ :=
  (if p = 1 then 1 else 0) + (if q = 1 then 1 else 0)

/-- X2: the pointwise degree budget requires r + ε ≤ x + 1. -/
lemma x_demand (p q r e : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hbudget : p + q + r + e = 5) :
    r + e ≤ singletonCount p q + 1 := by
  unfold singletonCount
  split_ifs <;> omega

/-- X2: summation of the local degree demand and joint capacity eight.
Assumptions on the two-block capacity and the handshaking sum are exposed;
they must be proved from the actual graph before this gives a route theorem. -/
lemma remainder_edges_le_six {W : Type*} (L : Finset W)
    (hL : L.card = 7) (p q r e : W → ℕ) (E : ℕ)
    (hp : ∀ s ∈ L, 1 ≤ p s) (hq : ∀ s ∈ L, 1 ≤ q s)
    (hbudget : ∀ s ∈ L, p s + q s + r s + e s = 5)
    (hcapacity : ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8)
    (hroot : ∑ s ∈ L, e s = 3)
    (hhandshake : ∑ s ∈ L, r s = 2 * E) : E ≤ 6 := by
  have hsum : (∑ s ∈ L, (r s + e s)) ≤ ∑ s ∈ L, (singletonCount (p s) (q s) + 1) :=
    sum_le_sum (fun s hs => x_demand (p s) (q s) (r s) (e s) (hp s hs) (hq s hs) (hbudget s hs))
  rw [sum_add_distrib, sum_add_distrib, hroot, hhandshake] at hsum
  have hones : (∑ _s ∈ L, (1 : ℕ)) = 7 := by
    simp [hL]
  rw [hones] at hsum
  omega

/-- X4: a black four-clique on the eight-vertex restricted graph can be
extended by the matched edge endpoint and opposite root. -/
lemma lift_finish (h : Good G) (I : Finset V) (hI : I.card = 4)
    (hII : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (p z : V) (hp : p ∉ I) (hz : z ∉ I)
    (hpz : p ≠ z) (hpzB : ¬ G.Adj p z)
    (hpI : ∀ x ∈ I, ¬ G.Adj p x)
    (hzI : ∀ x ∈ I, ¬ G.Adj z x) : False := by
  classical
  have hp' : p ∉ insert z I := by simp [hpz, hp]
  have hpI' : ∀ x ∈ insert z I, ¬ G.Adj p x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hpzB
    · exact hpI x hx
  have hbad := h.ind _ (indep_insert (indep_insert hII hzI) hpI')
  rw [card_insert_of_notMem hp', card_insert_of_notMem hz, hI] at hbad
  omega


/-- The size of the neighbourhood label in one block. -/
def blockLabel (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (s : V) : Finset V :=
  B.filter (fun x => G.Adj s x)

/-- X2: cardinality of the singleton-component domain is at most four.
This derives capacity from the actual graph rather than assuming it. -/
lemma block_singleton_capacity (h : Good G) (B L : Finset V)
    (hB : B.card = 4) (hBI : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hLB : Disjoint L B) (z : V) (hzB : z ∉ B) (hzL : z ∉ L)
    (hzBblack : ∀ b ∈ B, ¬ G.Adj z b)
    (hzLblack : ∀ s ∈ L, ¬ G.Adj s z) :
    (L.filter (fun s => (blockLabel G B s).card = 1)).card ≤ 4 := by
  classical
  let S := L.filter (fun s => (blockLabel G B s).card = 1)
  have hchoose : ∀ s : V, ∃ x, s ∈ S → blockLabel G B s = {x} := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨x, hx⟩ := card_eq_one.1 (mem_filter.1 hs).2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨z, fun e => False.elim (hs e)⟩
  choose f hf using hchoose
  have hfm : ∀ s ∈ S, f s ∈ B ∧ G.Adj s (f s) := by
    intro s hs
    have hm : f s ∈ blockLabel G B s := by rw [hf s hs]; simp
    exact mem_filter.1 hm
  have hnone : ∀ s ∈ S, ∀ x ∈ B.erase (f s), ¬ G.Adj s x := by
    intro s hs x hx he
    have hm : x ∈ blockLabel G B s := mem_filter.2 ⟨(mem_erase.1 hx).2, he⟩
    rw [hf s hs, mem_singleton] at hm
    exact (mem_erase.1 hx).1 hm
  have hsub : S ⊆ L := filter_subset _ _
  have hle : S.card ≤ B.card := by
    apply card_le_card_of_injOn f
    · intro s hs
      exact mem_coe.2 (hfm s (mem_coe.1 hs)).1
    · intro s hs t ht he
      have hs' := mem_coe.1 hs
      have ht' := mem_coe.1 ht
      by_contra hne
      have hsB : s ∉ B := fun e => (disjoint_left.1 hLB) (hsub hs') e
      have htB : t ∉ B := fun e => (disjoint_left.1 hLB) (hsub ht') e
      have hsz : s ≠ z := fun e => hzL (e ▸ hsub hs')
      have htz : t ≠ z := fun e => hzL (e ▸ hsub ht')
      have htx : G.Adj t (f s) := by rw [he]; exact (hfm t ht').2
      have htN : ∀ x ∈ B.erase (f s), ¬ G.Adj t x := by rw [he]; exact hnone t ht'
      exact singleton_target_injective h B hB hBI s t (f s) z (hfm s hs').1
        hsB htB hzB hne hsz htz (hfm s hs').2 htx
        (hnone s hs') htN (fun x hx => hzBblack x (mem_erase.1 hx).2)
        (hzLblack s (hsub hs')) (hzLblack t (hsub ht'))
  rw [hB] at hle
  exact hle

/-- Arithmetic form of the joint capacity: two singleton domains each of size
at most four contribute at most eight X-lines. -/
lemma joint_capacity {W : Type*} (L : Finset W) (p q : W → ℕ)
    (hp : (L.filter (fun s => p s = 1)).card ≤ 4)
    (hq : (L.filter (fun s => q s = 1)).card ≤ 4) :
    ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8 := by
  classical
  have h1 : (∑ s ∈ L, (if p s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => p s = 1)).card := by
    rw [← sum_filter]
    simp
  have h2 : (∑ s ∈ L, (if q s = 1 then 1 else 0 : ℕ)) =
      (L.filter (fun s => q s = 1)).card := by
    rw [← sum_filter]
    simp
  simp only [singletonCount, sum_add_distrib, h1, h2]
  omega



/-! ### X1 and X2: graph-level partition and capacity integration -/

/-- Restriction of the red graph to the remainder, with all vertices outside
the remainder isolated. This keeps the vertex type unchanged. -/
def xRestricted (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ L ∧ b ∈ L
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.irrefl h.1⟩

noncomputable def xEdgeCount (G : SimpleGraph V) (L : Finset V) : ℕ := by
  classical
  exact (xRestricted G L).edgeFinset.card

/-- Apply the graph handshaking lemma to the actual seven-vertex remainder. -/
lemma x_handshake (L : Finset V) :
    (∑ s ∈ L, (blockLabel G L s).card) = 2 * xEdgeCount G L := by
  classical
  let H := xRestricted G L
  have hdeg : ∀ s : V, H.degree s = (if s ∈ L then (blockLabel G L s).card else 0) := by
    intro s
    have heq : H.neighborFinset s = if s ∈ L then blockLabel G L s else ∅ := by
      ext t
      rw [mem_neighborFinset]
      by_cases hs : s ∈ L <;>
        simp [H, xRestricted, blockLabel, hs, and_comm]
    change (H.neighborFinset s).card = _
    rw [heq]
    by_cases hs : s ∈ L <;> simp [hs]
  have hs := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun s _ => hdeg s), ← sum_filter] at hs
  have hf : (univ : Finset V).filter (fun s => s ∈ L) = L := by ext s; simp
  rw [hf] at hs
  exact hs

/-- A remainder vertex must have a red neighbour in either opposing black
four-clique, since otherwise that clique together with it and the opposite
root would give six mutually non-adjacent vertices. -/
lemma x_label_positive (h : Good G) (B : Finset V) (s z : V)
    (hB : B.card = 4) (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hsB : s ∉ B) (hzB : z ∉ B) (hsz : s ≠ z)
    (hzblack : ∀ b ∈ B, ¬ G.Adj z b) (hszblack : ¬ G.Adj s z) :
    1 ≤ (blockLabel G B s).card := by
  classical
  by_contra hlt
  have he : blockLabel G B s = ∅ := card_eq_zero.1 (by omega)
  have hsblack : ∀ b ∈ B, ¬ G.Adj s b := by
    intro b hb hab
    have hm : b ∈ blockLabel G B s := mem_filter.2 ⟨hb, hab⟩
    rw [he] at hm
    exact notMem_empty b hm
  have hsn : s ∉ insert z B := by simp [hsz, hsB]
  have hsi : ∀ b ∈ insert z B, ¬ G.Adj s b := by
    intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact hszblack
    · exact hsblack b hb
  have hc := h.ind _ (indep_insert (indep_insert hBI hzblack) hsi)
  rw [card_insert_of_notMem hsn, card_insert_of_notMem hzB, hB] at hc
  omega

/-- The concrete X1 root and X2 numerical conclusions needed by X3–X4.
All fields are derived below from the common prerequisites; none are axioms. -/
structure XConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] where
  u : V
  z : V
  v : V
  P : Finset V
  T : Finset V
  L : Finset V
  Pcard : P.card = 4
  Tcard : T.card = 4
  Lcard : L.card = 7
  Pind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b
  Tind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b
  PT : Disjoint P T
  LP : Disjoint L P
  LT : Disjoint L T
  zP : ∀ b ∈ P, ¬ G.Adj z b
  uT : ∀ b ∈ T, ¬ G.Adj u b
  uL : ∀ b ∈ L, ¬ G.Adj u b
  zL : ∀ b ∈ L, ¬ G.Adj z b
  uLnot : u ∉ L
  zLnot : z ∉ L
  vLnot : v ∉ L
  zPnot : z ∉ P
  uTnot : u ∉ T
  uz : u ≠ z
  uzblack : ¬ G.Adj u z
  noFour : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3
  pPos : ∀ s ∈ L, 1 ≤ (blockLabel G P s).card
  tPos : ∀ s ∈ L, 1 ≤ (blockLabel G T s).card
  budget : ∀ s ∈ L, (blockLabel G P s).card + (blockLabel G T s).card +
    (blockLabel G L s).card + (if G.Adj s v then 1 else 0) = 5
  vThree : (blockLabel G L v).card = 3
  cap : ∑ s ∈ L, singletonCount (blockLabel G P s).card (blockLabel G T s).card ≤ 8
  sparse : xEdgeCount G L ≤ 6

set_option maxHeartbeats 2000000 in
/-- X1 and X2, starting with a codegree-one black edge and deriving the
actual six-edge upper bound. No use of the matching route. -/
theorem exists_x_configuration (h : Good G) (hV : Fintype.card V = 18) (u : V) :
    Nonempty (XConfiguration G) := by
  classical
  obtain ⟨z, hzu, huzB, hcode⟩ := exists_unique_common h hV u
  obtain ⟨v, hv⟩ := card_eq_one.1 hcode
  have hvN : v ∈ G.neighborFinset u ∩ G.neighborFinset z := by rw [hv]; simp
  obtain ⟨huv, hzv⟩ := mem_inter.1 hvN
  rw [mem_neighborFinset] at huv hzv
  have huvne : u ≠ v := by intro e; subst v; exact G.irrefl huv
  have hzvne : z ≠ v := by intro e; subst v; exact G.irrefl hzv
  let P := (G.neighborFinset u).erase v
  let T := (G.neighborFinset z).erase v
  have hP : P.card = 4 := by
    dsimp [P]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv), deg_eq h hV u]
  have hT : T.card = 4 := by
    dsimp [T]
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hzv), deg_eq h hV z]
  have hPm : ∀ x ∈ P, x ≠ v ∧ G.Adj u x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hTm : ∀ x ∈ T, x ≠ v ∧ G.Adj z x := by
    intro x hx
    exact ⟨(mem_erase.1 hx).1, (mem_neighborFinset _ _ _).1 (mem_erase.1 hx).2⟩
  have hPI : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hPm x hx).2 (hPm y hy).2
  have hTI : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y :=
    fun x hx y hy => h.tri (hTm x hx).2 (hTm y hy).2
  have hzP : ∀ x ∈ P, ¬ G.Adj z x := by
    intro x hx he
    have hm : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (hPm x hx).2, (mem_neighborFinset _ _ _).2 he⟩
    rw [hv, mem_singleton] at hm
    exact (hPm x hx).1 hm
  have huT : ∀ x ∈ T, ¬ G.Adj u x := by
    intro x hx he
    have hm : x ∈ G.neighborFinset u ∩ G.neighborFinset z :=
      mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 he, (mem_neighborFinset _ _ _).2 (hTm x hx).2⟩
    rw [hv, mem_singleton] at hm
    exact (hTm x hx).1 hm
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hzP x hx (hTm x hy).2
  have huP : u ∉ P := fun hx => G.irrefl (hPm u hx).2
  have hzT : z ∉ T := fun hx => G.irrefl (hTm z hx).2
  have huTn : u ∉ T := fun hx => huzB (hTm u hx).2.symm
  have hzPn : z ∉ P := fun hx => huzB (hPm z hx).2
  have hvP : v ∉ P := fun hx => (hPm v hx).1 rfl
  have hvT : v ∉ T := fun hx => (hTm v hx).1 rfl
  have hvK : v ∉ P ∪ T := by simp [hvP, hvT]
  have hzK : z ∉ insert v (P ∪ T) := by simp [hzvne, hzPn, hzT]
  have huK : u ∉ insert z (insert v (P ∪ T)) := by simp [Ne.symm hzu, huvne, huP, huTn]
  let K := insert u (insert z (insert v (P ∪ T)))
  have hK : K.card = 11 := by
    dsimp [K]
    rw [card_insert_of_notMem huK, card_insert_of_notMem hzK, card_insert_of_notMem hvK,
      card_union_of_disjoint hPT, hP, hT]
  let L := (univ : Finset V) \ K
  have hL : L.card = 7 := by
    have hc := card_sdiff_add_card_eq_card (show K ⊆ (univ : Finset V) from subset_univ _)
    rw [card_univ, hV, hK] at hc
    change L.card + 11 = 18 at hc
    omega
  have hsep : ∀ s ∈ L, s ≠ u ∧ s ≠ z ∧ s ≠ v ∧ s ∉ P ∧ s ∉ T := by
    intro s hs
    have hn : s ∉ K := (mem_sdiff.1 hs).2
    simpa [K, mem_insert, mem_union, not_or] using hn
  have hCover : ∀ x : V, x = u ∨ x = z ∨ x = v ∨ x ∈ P ∨ x ∈ T ∨ x ∈ L := by
    intro x
    by_cases hx : x ∈ K
    · have he : x = u ∨ x = z ∨ x = v ∨ x ∈ P ∨ x ∈ T := by simpa [K, mem_union] using hx
      rcases he with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨mem_univ _, hx⟩)))))
  have huL : ∀ s ∈ L, ¬ G.Adj u s := by
    intro s hs he
    exact (hsep s hs).2.2.2.1 (mem_erase.2 ⟨(hsep s hs).2.2.1, (mem_neighborFinset _ _ _).2 he⟩)
  have hzL : ∀ s ∈ L, ¬ G.Adj z s := by
    intro s hs he
    exact (hsep s hs).2.2.2.2 (mem_erase.2 ⟨(hsep s hs).2.2.1, (mem_neighborFinset _ _ _).2 he⟩)
  have huLn : u ∉ L := fun hx => (hsep u hx).1 rfl
  have hzLn : z ∉ L := fun hx => (hsep z hx).2.1 rfl
  have hvLn : v ∉ L := fun hx => (hsep v hx).2.2.1 rfl
  have hLP : Disjoint L P := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (hsep x hx).2.2.2.1 hy
  have hLT : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (hsep x hx).2.2.2.2 hy
  have hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3 := by
    intro I hIL hII
    have hzi : z ∉ I := fun hx => hzLn (hIL hx)
    have hui : u ∉ I := fun hx => huLn (hIL hx)
    have hu' : u ∉ insert z I := by simp [Ne.symm hzu, hui]
    have huI : ∀ a ∈ insert z I, ¬ G.Adj u a := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact huzB
      · exact huL a (hIL ha)
    have hc := h.ind _ (indep_insert (indep_insert hII (fun a ha => hzL a (hIL ha))) huI)
    rw [card_insert_of_notMem hu', card_insert_of_notMem hzi] at hc
    omega
  have hp : ∀ s ∈ L, 1 ≤ (blockLabel G P s).card := by
    intro s hs
    exact x_label_positive h P s z hP hPI ((hsep s hs).2.2.2.1) hzPn
      (hsep s hs).2.1 hzP (fun he => hzL s hs he.symm)
  have ht : ∀ s ∈ L, 1 ≤ (blockLabel G T s).card := by
    intro s hs
    exact x_label_positive h T s u hT hTI ((hsep s hs).2.2.2.2) huTn
      (hsep s hs).1 huT (fun he => huL s hs he.symm)
  have hvPn : ∀ s ∈ P, ¬ G.Adj v s := fun s hs => h.tri huv (hPm s hs).2
  have hvTn : ∀ s ∈ T, ¬ G.Adj v s := fun s hs => h.tri hzv (hTm s hs).2
  have hvN' : G.neighborFinset v = insert u (insert z (blockLabel G L v)) := by
    ext a
    rw [mem_neighborFinset, mem_insert, mem_insert]
    constructor
    · intro ha
      rcases hCover a with rfl | rfl | rfl | haP | haT | haL
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (G.irrefl ha).elim
      · exact (hvPn a haP ha).elim
      · exact (hvTn a haT ha).elim
      · exact Or.inr (Or.inr (mem_filter.2 ⟨haL, ha⟩))
    · rintro (rfl | rfl | ha)
      · exact huv.symm
      · exact hzv.symm
      · exact (mem_filter.1 ha).2
  have hzNot : z ∉ blockLabel G L v := fun hx => hzLn (mem_filter.1 hx).1
  have huNot : u ∉ insert z (blockLabel G L v) := by
    simp only [mem_insert, not_or]
    exact ⟨Ne.symm hzu, fun hx => huLn (mem_filter.1 hx).1⟩
  have hvThree : (blockLabel G L v).card = 3 := by
    have hd := deg_eq h hV v
    rw [hvN', card_insert_of_notMem huNot, card_insert_of_notMem hzNot] at hd
    omega
  have hbudget : ∀ s ∈ L, (blockLabel G P s).card + (blockLabel G T s).card +
      (blockLabel G L s).card + (if G.Adj s v then 1 else 0) = 5 := by
    intro s hs
    let A := blockLabel G P s
    let B := blockLabel G T s
    let C := blockLabel G L s
    let D : Finset V := if G.Adj s v then {v} else ∅
    have hAs : A ⊆ P := filter_subset _ _
    have hBs : B ⊆ T := filter_subset _ _
    have hCs : C ⊆ L := filter_subset _ _
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.disjoint_left.1 hPT) (hAs ha) (hBs hb)
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro a ha hc
      rcases mem_union.1 ha with ha | hb
      · exact (Finset.disjoint_left.1 hLP) (hCs hc) (hAs ha)
      · exact (Finset.disjoint_left.1 hLT) (hCs hc) (hBs hb)
    have hvABC : v ∉ (A ∪ B) ∪ C := by
      simp only [mem_union, not_or]
      exact ⟨⟨fun hv => hvP (hAs hv), fun hv => hvT (hBs hv)⟩, fun hv => hvLn (hCs hv)⟩
    have hABCD : Disjoint ((A ∪ B) ∪ C) D := by
      by_cases he : G.Adj s v
      · rw [Finset.disjoint_left]
        intro a ha hd
        have e : a = v := by simpa [D, he] using hd
        exact hvABC (e ▸ ha)
      · simp [D, he]
    have hD : D.card = if G.Adj s v then 1 else 0 := by
      by_cases he : G.Adj s v <;> simp [D, he]
    have hN : G.neighborFinset s = ((A ∪ B) ∪ C) ∪ D := by
      ext a
      rw [mem_neighborFinset]
      simp only [mem_union, A, B, C, blockLabel, mem_filter]
      constructor
      · intro ha
        rcases hCover a with rfl | rfl | rfl | haP | haT | haL
        · exact (huL s hs ha.symm).elim
        · exact (hzL s hs ha.symm).elim
        · exact Or.inr (by simp [D, ha])
        · exact Or.inl (Or.inl (Or.inl ⟨haP, ha⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨haT, ha⟩))
        · exact Or.inl (Or.inr ⟨haL, ha⟩)
      · rintro (((ha | hb) | hc) | hd)
        · exact ha.2
        · exact hb.2
        · exact hc.2
        · by_cases he : G.Adj s v
          · have e : a = v := by simpa [D, he] using hd
            simpa [e] using he
          · simp [D, he] at hd
    have hd := deg_eq h hV s
    rw [hN, card_union_of_disjoint hABCD, card_union_of_disjoint hABC,
      card_union_of_disjoint hAB, hD] at hd
    exact hd
  have hcapP := block_singleton_capacity h P L hP hPI hLP z hzPn hzLn
    hzP (fun s hs he => hzL s hs he.symm)
  have hcapT := block_singleton_capacity h T L hT hTI hLT u huTn huLn
    huT (fun s hs he => huL s hs he.symm)
  have hcap := joint_capacity L (fun s => (blockLabel G P s).card)
    (fun s => (blockLabel G T s).card) hcapP hcapT
  have hroot : (∑ s ∈ L, (if G.Adj s v then 1 else 0 : ℕ)) = 3 := by
    have he : L.filter (fun s => G.Adj s v) = blockLabel G L v := by
      ext s
      simp only [blockLabel, mem_filter]
      exact ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, he, hvThree]
  have hsparse := remainder_edges_le_six L hL (fun s => (blockLabel G P s).card)
    (fun s => (blockLabel G T s).card) (fun s => (blockLabel G L s).card)
    (fun s => if G.Adj s v then 1 else 0) (xEdgeCount G L)
    hp ht hbudget hcap hroot (x_handshake (G := G) L)
  exact ⟨⟨u, z, v, P, T, L, hP, hT, hL, hPI, hTI, hPT, hLP, hLT,
    hzP, huT, huL, hzL, huLn, hzLn, hvLn, hzPn, huTn, Ne.symm hzu,
    huzB, hNo4, hp, ht, hbudget, hvThree, hcap, hsparse⟩⟩



/-! ### X3: the seven-vertex sparse remainder

The paper obtains the five-cycle using a shortest odd cycle. Here we prove the
same structural conclusions via a degree-one vertex and the five-vertex
triangle-free graph with independence number at most two. This is an
analytic alternative proof of the local X3 lemma, not a classification search.
The final lift uses only the displayed properties of the five-vertex block.
-/

structure XSparse (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) where
  p : V
  q : V
  H : Finset V
  pL : p ∈ L
  qL : q ∈ L
  pqne : p ≠ q
  pq : G.Adj p q
  Hsub : H ⊆ L
  Hcard : H.card = 5
  pHnot : p ∉ H
  qHnot : q ∉ H
  cover : insert p (insert q H) = L
  pHblack : ∀ s ∈ H, ¬ G.Adj p s
  qHblack : ∀ s ∈ H, ¬ G.Adj q s
  pDeg : (blockLabel G L p).card = 1
  qDeg : (blockLabel G L q).card = 1
  HnoThree : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2
  HtwoRegular : ∀ s ∈ H, (blockLabel G H s).card = 2

set_option maxHeartbeats 2000000 in
/-- A sparse triangle-free seven-vertex graph with independence number at
most three has a disjoint edge and a two-regular triangle-free five-vertex
block (hence a five-cycle). No enumeration is used. -/
theorem x_sparse_structure_of_degree_sum (h : Good G) (L : Finset V)
    (hL : L.card = 7)
    (hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3)
    (hsum : (∑ s ∈ L, (blockLabel G L s).card) ≤ 12) :
    Nonempty (XSparse G L) := by
  classical
  -- No isolated vertex: its other six vertices contain an independent triple.
  have hpos : ∀ s ∈ L, 1 ≤ (blockLabel G L s).card := by
    intro s hs
    by_contra hn
    have hzero : blockLabel G L s = ∅ := card_eq_zero.1 (by omega)
    let M := L.erase s
    have hM : M.card = 6 := by dsimp [M]; rw [card_erase_of_mem hs, hL]
    obtain ⟨I, hI, hIc, hII⟩ := exists_indep h ramseyProp_3_3_6 M (by omega)
    have hsI : s ∉ I := fun hm => (mem_erase.1 (hI hm)).1 rfl
    have hIL : I ⊆ L := fun a ha => mem_of_mem_erase (hI ha)
    have hsB : ∀ a ∈ I, ¬ G.Adj s a := by
      intro a ha he
      have hm : a ∈ blockLabel G L s := mem_filter.2 ⟨hIL ha, he⟩
      rw [hzero] at hm
      exact notMem_empty a hm
    have hsub : insert s I ⊆ L := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hs
      · exact hIL ha
    have hc := hNo4 _ hsub (indep_insert hII hsB)
    rw [card_insert_of_notMem hsI, hIc] at hc
    omega
  -- With seven vertices and total degree at most twelve, a leaf exists.
  have hleaf : ∃ p ∈ L, (blockLabel G L p).card ≤ 1 := by
    by_contra hn
    have hmin : ∀ s ∈ L, 2 ≤ (blockLabel G L s).card := by
      intro s hs
      by_contra hlt
      exact hn ⟨s, hs, by omega⟩
    have hbig : 14 ≤ ∑ s ∈ L, (blockLabel G L s).card := by
      calc
        14 = ∑ _s ∈ L, (2 : ℕ) := by simp [hL]
        _ ≤ _ := sum_le_sum hmin
    omega
  obtain ⟨p, hp, hpLo⟩ := hleaf
  have hpDeg : (blockLabel G L p).card = 1 := by have := hpos p hp; omega
  obtain ⟨q, hqeq⟩ := card_eq_one.1 hpDeg
  have hqmem : q ∈ blockLabel G L p := by rw [hqeq]; simp
  obtain ⟨hq, hpq⟩ := mem_filter.1 hqmem
  have hpqne : p ≠ q := by intro e; subst q; exact G.irrefl hpq
  have hqEp : q ∈ L.erase p := mem_erase.2 ⟨Ne.symm hpqne, hq⟩
  let H := (L.erase p).erase q
  have hH : H.card = 5 := by
    dsimp [H]
    rw [card_erase_of_mem hqEp, card_erase_of_mem hp, hL]
  have hpH : p ∉ H := fun hm => (mem_erase.1 (mem_erase.1 hm).2).1 rfl
  have hqH : q ∉ H := fun hm => (mem_erase.1 hm).1 rfl
  have hHL : H ⊆ L := fun a ha => mem_of_mem_erase (mem_of_mem_erase ha)
  have hcoverQ : insert q H = L.erase p := insert_erase hqEp
  have hcover : insert p (insert q H) = L := by rw [hcoverQ, insert_erase hp]
  have hpBlack : ∀ s ∈ H, ¬ G.Adj p s := by
    intro s hs he
    have hm : s ∈ blockLabel G L p := mem_filter.2 ⟨hHL hs, he⟩
    rw [hqeq, mem_singleton] at hm
    exact (mem_erase.1 hs).1 hm
  have hNo3 : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2 := by
    intro I hIH hII
    have hpI : p ∉ I := fun hm => hpH (hIH hm)
    have hsub : insert p I ⊆ L := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hp
      · exact hHL (hIH ha)
    have hc := hNo4 _ hsub (indep_insert hII (fun a ha => hpBlack a (hIH ha)))
    rw [card_insert_of_notMem hpI] at hc
    omega
  -- Every vertex of the five-vertex block has two red neighbours:
  -- at most two by triangle-freeness, at least two since three black
  -- neighbours would contain an independent pair.
  have hRegular : ∀ s ∈ H, (blockLabel G H s).card = 2 := by
    intro s hs
    have hhi : (blockLabel G H s).card ≤ 2 :=
      hNo3 _ (filter_subset _ _) (fun a ha b hb =>
        h.tri (mem_filter.1 ha).2 (mem_filter.1 hb).2)
    by_contra hlo
    let N := (H.erase s).filter (fun t => ¬ G.Adj s t)
    have heq : (H.erase s).filter (fun t => G.Adj s t) = blockLabel G H s := by
      ext t
      simp only [blockLabel, mem_filter, mem_erase]
      constructor
      · intro ht
        exact ⟨ht.1.2, ht.2⟩
      · intro ht
        refine ⟨⟨?_, ht.1⟩, ht.2⟩
        intro e
        subst t
        exact G.irrefl ht.2
    have hsplit := card_filter_add_card_filter_not (s := H.erase s) (fun t => G.Adj s t)
    rw [heq, card_erase_of_mem hs, hH] at hsplit
    change (blockLabel G H s).card + N.card = 5 - 1 at hsplit
    have hN : 3 ≤ N.card := by omega
    obtain ⟨I, hIN, hIc, hII⟩ := exists_indep h (ramseyProp_two 3).symm N hN
    have hsI : s ∉ I := fun hm => (mem_erase.1 (mem_filter.1 (hIN hm)).1).1 rfl
    have hsub : insert s I ⊆ H := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact hs
      · exact mem_of_mem_erase (mem_filter.1 (hIN ha)).1
    have hsB : ∀ a ∈ I, ¬ G.Adj s a := fun a ha => (mem_filter.1 (hIN ha)).2
    have hc := hNo3 _ hsub (indep_insert hII hsB)
    rw [card_insert_of_notMem hsI, hIc] at hc
    omega
  have hHlower : 10 ≤ ∑ s ∈ H, (blockLabel G L s).card := by
    calc
      10 = ∑ _s ∈ H, (2 : ℕ) := by simp [hH]
      _ ≤ _ := sum_le_sum (fun s hs => by
        have hle : (blockLabel G H s).card ≤ (blockLabel G L s).card := by
          apply card_le_card
          intro a ha
          exact mem_filter.2 ⟨hHL (mem_filter.1 ha).1, (mem_filter.1 ha).2⟩
        rw [hRegular s hs] at hle
        exact hle)
  have hpnot : p ∉ insert q H := by simp [hpqne, hpH]
  have hparts : (∑ s ∈ L, (blockLabel G L s).card) =
      (blockLabel G L p).card + (blockLabel G L q).card +
        ∑ s ∈ H, (blockLabel G L s).card := by
    calc
      _ = ∑ s ∈ insert p (insert q H), (blockLabel G L s).card := by rw [hcover]
      _ = _ := by rw [sum_insert hpnot, sum_insert hqH]; omega
  have hqDeg : (blockLabel G L q).card = 1 := by
    rw [hparts, hpDeg] at hsum
    have hqpos := hpos q hq
    omega
  obtain ⟨a, haeq⟩ := card_eq_one.1 hqDeg
  have hpMem : p ∈ blockLabel G L q := mem_filter.2 ⟨hp, hpq.symm⟩
  rw [haeq, mem_singleton] at hpMem
  have hqBlack : ∀ s ∈ H, ¬ G.Adj q s := by
    intro s hs he
    have hm : s ∈ blockLabel G L q := mem_filter.2 ⟨hHL hs, he⟩
    rw [haeq, mem_singleton] at hm
    exact hpH ((hm.trans hpMem.symm) ▸ hs)
  exact ⟨⟨p, q, H, hp, hq, hpqne, hpq, hHL, hH, hpH, hqH, hcover,
    hpBlack, hqBlack, hpDeg, hqDeg, hNo3, hRegular⟩⟩

/-- X3 in the rooted configuration, by the local sparse-structure lemma. -/
theorem x_sparse_structure (h : Good G) (x : XConfiguration G) :
    Nonempty (XSparse G x.L) := by
  apply x_sparse_structure_of_degree_sum h x.L x.Lcard x.noFour
  rw [x_handshake]
  have hs : xEdgeCount G x.L ≤ 6 := x.sparse
  omega


/-! ### X4: the nine-vertex lift and end-to-end X-line theorem -/

set_option maxHeartbeats 1200000 in
/-- On the eight vertices B ∪ H, add an auxiliary point red to the three
independent vertices of B and black to the five vertices of H. The Ramsey
bound R(3,4) ≤ 9 gives an independent four-set not using the auxiliary
point, because H itself has no independent triple. -/
lemma x_nine_lift (h : Good G) (B H : Finset V) (d : V)
    (hB : B.card = 3) (hH : H.card = 5) (hBH : Disjoint B H)
    (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hHNo3 : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2) :
    ∃ I ⊆ B ∪ H, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  classical
  let S := B ∪ H
  have hS : S.card = 8 := by
    dsimp [S]
    rw [card_union_of_disjoint hBH, hB, hH]
  let A := {a // a ∈ S}
  let rel : Option A → Option A → Prop := fun a b =>
    match a, b with
    | none, none => False
    | none, some b => b.val ∈ B
    | some a, none => a.val ∈ B
    | some a, some b => G.Adj a.val b.val
  have hsymm : ∀ a b, rel a b → rel b a := by
    intro a b hab
    cases a with
    | none => cases b <;> exact hab
    | some a =>
      cases b with
      | none => exact hab
      | some b =>
        change G.Adj a.val b.val at hab
        exact hab.symm
  have hirrefl : ∀ a, ¬ rel a a := by
    intro a ha
    cases a with
    | none => exact ha
    | some a =>
      change G.Adj a.val a.val at ha
      exact G.irrefl ha
  let F : SimpleGraph (Option A) := ⟨rel, ⟨hsymm⟩, ⟨hirrefl⟩⟩
  have htri : ∀ a b c, F.Adj a b → F.Adj a c → ¬ F.Adj b c := by
    intro a b c hab hac hbc
    cases a <;> cases b <;> cases c <;> simp only [F, rel] at hab hac hbc
    · exact hBI _ hab _ hac hbc
    · exact hBI _ hab _ hbc hac
    · exact hBI _ hac _ hbc hab
    · exact h.tri hab hac hbc
  have hA : Fintype.card A = 8 := by
    dsimp [A]
    rw [Fintype.card_coe, hS]
  have hCard : 9 ≤ Fintype.card (Option A) := by rw [Fintype.card_option, hA] <;> omega
  rcases ramseyProp_3_4_9.of_card hCard F with h1 | h1
  · exfalso
    rw [exists_triangle_iff] at h1
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h1
    exact htri a b c hab hac hbc
  · unfold CliqueFree at h1
    push Not at h1
    obtain ⟨J, hJ⟩ := h1
    have hJc : J.card = 4 := hJ.card_eq
    have hJI : ∀ a ∈ J, ∀ b ∈ J, ¬ F.Adj a b := by
      intro a ha b hb hab
      by_cases e : a = b
      · rw [e] at hab
        exact F.irrefl hab
      · have hc := hJ.isClique (mem_coe.2 ha) (mem_coe.2 hb) e
        rw [compl_adj] at hc
        exact hc.2 hab
    let f : Option A → V := fun a =>
      match a with
      | none => d
      | some x => x.val
    have hProject : ∀ K : Finset (Option A), none ∉ K →
        (∀ a ∈ K, ∀ b ∈ K, ¬ F.Adj a b) →
        (K.image f).card = K.card ∧ K.image f ⊆ S ∧
          (∀ a ∈ K.image f, ∀ b ∈ K.image f, ¬ G.Adj a b) := by
      intro K hn hKI
      have hinj : Set.InjOn f (↑K : Set (Option A)) := by
        intro a ha b hb he
        cases a with
        | none => exact (hn (mem_coe.1 ha)).elim
        | some a =>
          cases b with
          | none => exact (hn (mem_coe.1 hb)).elim
          | some b =>
            have e : a.val = b.val := he
            exact congrArg some (Subtype.ext e)
      refine ⟨card_image_of_injOn hinj, ?_, ?_⟩
      · intro a ha
        obtain ⟨o, ho, rfl⟩ := mem_image.1 ha
        cases o with
        | none => exact (hn ho).elim
        | some a => exact a.property
      · intro a ha b hb
        obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
        obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
        cases a' with
        | none => exact (hn ha').elim
        | some a' =>
          cases b' with
          | none => exact (hn hb').elim
          | some b' => exact hKI _ ha' _ hb'
    have hnone : none ∉ J := by
      intro hn
      let K := J.erase none
      have hK : K.card = 3 := by dsimp [K]; rw [card_erase_of_mem hn, hJc]
      have hKn : none ∉ K := by simp [K]
      have hKI : ∀ a ∈ K, ∀ b ∈ K, ¬ F.Adj a b :=
        fun a ha b hb => hJI a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      obtain ⟨hkc, _, hki⟩ := hProject K hKn hKI
      have hKH : K.image f ⊆ H := by
        intro a ha
        obtain ⟨o, ho, rfl⟩ := mem_image.1 ha
        cases o with
        | none => exact (hKn ho).elim
        | some a =>
          have haB : a.val ∉ B := hJI none hn (some a) (mem_of_mem_erase ho)
          rcases mem_union.1 a.property with ha | ha
          · exact (haB ha).elim
          · exact ha
      have hbad := hHNo3 _ hKH hki
      omega
    obtain ⟨hc, hs, hi⟩ := hProject J hnone hJI
    exact ⟨J.image f, hs, hc.trans hJc, hi⟩

set_option maxHeartbeats 1000000 in
/-- Use the block containing the singleton attachment of the remainder
endpoint, then lift the resulting independent four-set with that endpoint
and the opposite root in the original graph. -/
lemma x_finish_block (h : Good G) (B H : Finset V) (s z : V)
    (hB : B.card = 4) (hH : H.card = 5) (hBH : Disjoint B H)
    (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hHNo3 : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2)
    (hsB : s ∉ B) (hsH : s ∉ H) (hzB : z ∉ B) (hzH : z ∉ H)
    (hsz : s ≠ z) (hszB : ¬ G.Adj s z)
    (hsHblack : ∀ b ∈ H, ¬ G.Adj s b)
    (hzBblack : ∀ b ∈ B, ¬ G.Adj z b)
    (hzHblack : ∀ b ∈ H, ¬ G.Adj z b)
    (hSingle : (blockLabel G B s).card = 1) : False := by
  classical
  obtain ⟨a, ha⟩ := card_eq_one.1 hSingle
  have ham : a ∈ blockLabel G B s := by rw [ha]; simp
  have haB : a ∈ B := (mem_filter.1 ham).1
  let C := B.erase a
  have hC : C.card = 3 := by dsimp [C]; rw [card_erase_of_mem haB, hB]
  have hCB : C ⊆ B := erase_subset _ _
  have hCH : Disjoint C H := by
    rw [Finset.disjoint_left]
    intro b hb hh
    exact (Finset.disjoint_left.1 hBH) (hCB hb) hh
  have hCI : ∀ b ∈ C, ∀ c ∈ C, ¬ G.Adj b c :=
    fun b hb c hc => hBI b (hCB hb) c (hCB hc)
  have hsC : ∀ b ∈ C, ¬ G.Adj s b := by
    intro b hb he
    have hm : b ∈ blockLabel G B s := mem_filter.2 ⟨hCB hb, he⟩
    rw [ha, mem_singleton] at hm
    exact (mem_erase.1 hb).1 hm
  obtain ⟨I, hIS, hIc, hII⟩ := x_nine_lift h C H s hC hH hCH hCI hHNo3
  have hsI : s ∉ I := by
    intro hm
    rcases mem_union.1 (hIS hm) with hm | hm
    · exact hsB (hCB hm)
    · exact hsH hm
  have hzI : z ∉ I := by
    intro hm
    rcases mem_union.1 (hIS hm) with hm | hm
    · exact hzB (hCB hm)
    · exact hzH hm
  have hsIB : ∀ b ∈ I, ¬ G.Adj s b := by
    intro b hb
    rcases mem_union.1 (hIS hb) with hb | hb
    · exact hsC b hb
    · exact hsHblack b hb
  have hzIB : ∀ b ∈ I, ¬ G.Adj z b := by
    intro b hb
    rcases mem_union.1 (hIS hb) with hb | hb
    · exact hzBblack b (hCB hb)
    · exact hzHblack b hb
  exact lift_finish h I hIc hII s z hsI hzI hsz hszB hsIB hzIB

set_option maxHeartbeats 1000000 in
/-- If the common neighbour meets either endpoint, its two block labels
have cardinalities one and two. Apply the nine-point lift to the singleton
side with the opposite root. -/
lemma x_finish_endpoint (h : Good G) (x : XConfiguration G) (y : XSparse G x.L)
    (s : V) (hsL : s ∈ x.L) (hsH : s ∉ y.H)
    (hsHblack : ∀ a ∈ y.H, ¬ G.Adj s a)
    (hsDeg : (blockLabel G x.L s).card = 1) (hvs : G.Adj x.v s) : False := by
  classical
  have hp := x.pPos s hsL
  have ht := x.tPos s hsL
  have hb := x.budget s hsL
  rw [hsDeg, if_pos hvs.symm] at hb
  have hone : (blockLabel G x.P s).card = 1 ∨ (blockLabel G x.T s).card = 1 := by omega
  rcases hone with hP | hT
  · have hPH : Disjoint x.P y.H := by
      rw [Finset.disjoint_left]
      intro a ha hh
      exact (Finset.disjoint_left.1 x.LP) (y.Hsub hh) ha
    exact x_finish_block h x.P y.H s x.z x.Pcard y.Hcard hPH x.Pind y.HnoThree
      ((Finset.disjoint_left.1 x.LP) hsL) hsH x.zPnot (fun hm => x.zLnot (y.Hsub hm))
      (fun he => x.zLnot (he ▸ hsL)) (fun he => x.zL s hsL he.symm)
      hsHblack x.zP (fun a ha => x.zL a (y.Hsub ha)) hP
  · have hTH : Disjoint x.T y.H := by
      rw [Finset.disjoint_left]
      intro a ha hh
      exact (Finset.disjoint_left.1 x.LT) (y.Hsub hh) ha
    exact x_finish_block h x.T y.H s x.u x.Tcard y.Hcard hTH x.Tind y.HnoThree
      ((Finset.disjoint_left.1 x.LT) hsL) hsH x.uTnot (fun hm => x.uLnot (y.Hsub hm))
      (fun he => x.uLnot (he ▸ hsL)) (fun he => x.uL s hsL he.symm)
      hsHblack x.uT (fun a ha => x.uL a (y.Hsub ha)) hT

set_option maxHeartbeats 1000000 in
/-- Entire X-line proof, independent of the red-edge matching completion. -/
theorem no_good_xline (h : Good G) (hV : Fintype.card V = 18) (u : V) : False := by
  classical
  obtain ⟨x⟩ := exists_x_configuration h hV u
  obtain ⟨y⟩ := x_sparse_structure h x
  have hvOne : G.Adj x.v y.p ∨ G.Adj x.v y.q := by
    by_contra hn
    push Not at hn
    let J := blockLabel G x.L x.v
    have hJ : J.card = 3 := x.vThree
    have hJH : J ⊆ y.H := by
      intro a ha
      obtain ⟨haL, hva⟩ := mem_filter.1 ha
      rw [← y.cover] at haL
      rcases mem_insert.1 haL with rfl | haL
      · exact (hn.1 hva).elim
      rcases mem_insert.1 haL with rfl | haH
      · exact (hn.2 hva).elim
      · exact haH
    have hJI : ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b :=
      fun a ha b hb => h.tri (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have hbad := y.HnoThree J hJH hJI
    omega
  rcases hvOne with hvp | hvq
  · exact x_finish_endpoint h x y y.p y.pL y.pHnot y.pHblack y.pDeg hvp
  · exact x_finish_endpoint h x y y.q y.qL y.qHnot y.qHblack y.qDeg hvq

theorem upper_xline : RamseyProp 3 6 18 := by
  intro G
  classical
  by_contra h
  have hg : Good G := good_of_not h
  exact no_good_xline hg (by simp) (0 : Fin 18)


end R36Paper

open R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem solution (h : Good G) (L : Finset V)
    (hL : L.card = 7)
    (hNo4 : ∀ I ⊆ L, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 3)
    (hsum : (∑ s ∈ L, (blockLabel G L s).card) ≤ 12) :
    Nonempty (XSparse G L) := by
  exact (by
    obtain ⟨y⟩ := R36Paper.x_sparse_structure_of_degree_sum (⟨h.tri, h.ind⟩) L hL hNo4 hsum
    exact ⟨⟨y.p, y.q, y.H, y.pL, y.qL, y.pqne, y.pq, y.Hsub, y.Hcard,
      y.pHnot, y.qHnot, y.cover, y.pHblack, y.qHblack, y.pDeg, y.qDeg,
      y.HnoThree, y.HtwoRegular⟩⟩)
