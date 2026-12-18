-- Prove2me | solution 1 for WeldedTreeHard.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:28.759112+00:00
-- url     : https://prove2.me/submissions/01d23e5b-2b4e-455b-804e-4546b33780a6

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

namespace WTH43

variable {n : ℕ}

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma recs_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1))
    (h1 : C b (edgeIdx l G b e) = none) (h2 : (C b).symm (edgeIdx l G b f) = none) :
    recs (addRec C b e f) = insert (e.1, f.1) (recs C) := by
  ext ⟨a, c⟩
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, Finset.mem_product]
  constructor
  · rintro ⟨b', ⟨i, j⟩, hij, hac⟩
    by_cases hb : b' = b
    · subst hb
      rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2] at hij
      split_ifs at hij with hi
      · left
        simp only [Option.some.injEq] at hij
        subst hi; subst hij
        simp only [Equiv.symm_apply_apply] at hac
        exact ⟨hac.1.symm, hac.2.symm⟩
      · right
        exact ⟨b', (i, j), hij, hac⟩
    · rw [addRec, Function.update_of_ne hb] at hij
      right
      exact ⟨b', (i, j), hij, hac⟩
  · rintro (⟨rfl, rfl⟩ | ⟨b', ⟨i, j⟩, hij, hac⟩)
    · refine ⟨b, (edgeIdx l G b e, edgeIdx l G b f), ?_, ?_⟩
      · rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2, if_pos rfl]
      · simp
    · refine ⟨b', (i, j), ?_, hac⟩
      by_cases hb : b' = b
      · subst hb
        rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2]
        have hi : i ≠ edgeIdx l G b' e := by
          rintro rfl
          rw [h1] at hij
          exact absurd hij (by simp)
        rw [if_neg hi]
        exact hij
      · rw [addRec, Function.update_of_ne hb]
        exact hij

lemma logVerts_sub_supp {l : ℕ} {G : WeldedInstance n} (I : Db l G) : logVerts I ⊆ supp I := by
  intro u hu
  unfold logVerts at hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨θ, hθ, hu⟩ := hu
  unfold supp suppOf
  rw [Finset.mem_union]
  right
  rw [Finset.mem_biUnion]
  refine ⟨θ, hθ, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  rcases hu with rfl | rfl
  · left; rfl
  · right; right; right; rfl

lemma mem_logVerts_of {l : ℕ} {G : WeldedInstance n} (I : Db l G) (u w : ℕ)
    (h : s(u, w) ∈ logEdges I) : w ∈ logVerts I := by
  unfold logEdges logEdgesOf at h
  rw [Finset.mem_image] at h
  obtain ⟨θ, hθ, hs⟩ := h
  unfold logVerts
  rw [Finset.mem_biUnion]
  refine ⟨θ, hθ, ?_⟩
  have hw : w ∈ s(θ.1.tail, θ.2.head n) := by rw [hs]; exact Sym2.mem_mk_right u w
  rw [Sym2.mem_iff] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hw

end WTH43

open WTH43 in
/-- **Lemma 4.3** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.3, p. 24). Fix some query basis `|l, α⟩_X`
and some database `I` which is not acted as identity by `p̃C_edg`, and assume that the queried edge
assignment is absent. For any database `J` which appears as a child in the plus state in (43) and (45),
there exists some logical edge `g` such that `Ê(J) = Ê(I) ⊔ {g}` (47), `|g ∩ Supp(I)| = 1` (48),
`|g ∩ V̂(I)| ≤ 1` (49).

**Formalization Note.** "Not acted as identity by `p̃C_edg`": `l ≠ 0`, `l ∈ Im(L)` with `v = L^{-1}(l)`,
`e = e_α(v) ≠ ⊥` with `b = b_edg(e) ∈ B_edg` (`permData`; direction `→` if `v = tail(e)`), and the available
set `A^ς_{e,b,I}` is nonempty. "The queried edge assignment is absent": `e ∉ Dom(C_b)` (`→`) or
`e ∉ Im(C_b)` (`←`). The children are `J = (L, C[e → f])` (`→`) or `(L, C[f → e])` (`←`), `f ∈ A^ς_{e,b,I}`.
The logical edge is `g = {u, w}` with `u ≠ w`; `⊔` is a union with `g ∉ Ê(I)`. `n ≥ 16` even, `l = n/2`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (x : ℕ) (α : Fin 3) (I : Db (n / 2) G) (v : ℕ) (b : PClass n (n / 2))
    (e : ↥(G.classEdges (n / 2) b.1)) (dir : Bool) (hx : x ≠ 0) (hv : invL I.1 x = some v)
    (he : permData (n / 2) G v α = some ⟨b, e, dir⟩)
    (habs : if dir then I.2 b (edgeIdx (n / 2) G b e) = none
      else (I.2 b).symm (edgeIdx (n / 2) G b e) = none)
    (hne : (avail I b dir).Nonempty) (f : ↥(G.classEdges (n / 2) b.1)) (hf : f ∈ avail I b dir) :
    let J : Db (n / 2) G := (I.1, if dir then addRec I.2 b e f else addRec I.2 b f e)
    ∃ u w : ℕ, u ≠ w ∧ s(u, w) ∉ logEdges I ∧ logEdges J = insert s(u, w) (logEdges I) ∧
      (({u, w} : Finset ℕ) ∩ supp I).card = 1 ∧ (({u, w} : Finset ℕ) ∩ logVerts I).card ≤ 1 := by
  intro J
  -- `v ∈ Dom(L)`
  have hdom : v ∈ domL I.1 := by
    rw [invL, if_neg hx, Option.bind_eq_some_iff] at hv
    obtain ⟨j, _, hj⟩ := hv
    rw [Option.map_eq_some_iff] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    unfold domL
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [PEquiv.eq_some_iff] at hi
    rw [hi]; rfl
  -- the endpoint data of `e = e_α(v)`
  have hperm : (dir = true → v = e.1.tail) ∧ (dir = false → v = e.1.head n) := by
    unfold permData at he
    split_ifs at he with h1
    split at he
    · exact absurd he (by simp)
    · rename_i e' _
      split_ifs at he with h2
      have he' := Option.some.inj he
      have key := congrArg (fun s : (Σ b : PClass n (n / 2), ↥(G.classEdges (n / 2) b.1) × Bool) =>
        ((s.2.1 : Edge), s.2.2)) he'
      simp only [Prod.mk.injEq] at key
      obtain ⟨hee, hdir⟩ := key
      rw [← hee, ← hdir]
      constructor
      · intro h; simpa using h
      · intro h
        have : ¬ v = e'.tail := by simpa using h
        rcases h2.2 with ⟨_, _, _, h3⟩
        rcases h3 with h3 | h3
        · exact absurd h3 this
        · exact h3
  have hVperm : v ∈ Vperm (n / 2) G := by
    unfold Vperm
    rw [Finset.mem_biUnion]
    refine ⟨b, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨e.1, e.2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases dir
    · exact Or.inr (hperm.2 rfl)
    · exact Or.inl (hperm.1 rfl)
  have hvsupp : v ∈ supp I := by
    unfold supp suppOf
    rw [Finset.mem_union]
    left
    exact Finset.mem_filter.mpr ⟨hdom, hVperm⟩
  unfold avail at hf
  rw [Finset.mem_filter] at hf
  obtain ⟨_, hf1, hf2, hf3⟩ := hf
  cases dir
  · -- `v = head(e)`: the new record is `f ↦ e`
    simp only [Bool.false_eq_true, if_false] at habs hf3
    have hvh : v = e.1.head n := hperm.2 rfl
    have hrecs : recs J.2 = insert (f.1, e.1) (recs I.2) := by
      show recs (addRec I.2 b f e) = _
      exact recs_addRec I.2 b f e hf1 habs
    have hwl : f.1.tail ∉ logVerts I := fun h => hf3 (logVerts_sub_supp I h)
    have hne : f.1.tail ≠ v := fun h => hf3 (h ▸ hvsupp)
    refine ⟨f.1.tail, v, hne, ?_, ?_, ?_, ?_⟩
    · intro h
      have := mem_logVerts_of I v f.1.tail (by rw [Sym2.eq_swap]; exact h)
      exact hwl this
    · show logEdgesOf n (recs J.2) = _
      rw [hrecs]
      unfold logEdges logEdgesOf
      rw [Finset.image_insert, ← hvh]
    · have : ({f.1.tail, v} : Finset ℕ) ∩ supp I = {v} := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · exact absurd hu hf3
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hvsupp⟩
      rw [this, Finset.card_singleton]
    · have : ({f.1.tail, v} : Finset ℕ) ∩ logVerts I ⊆ {v} := by
        intro u hu
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with ⟨rfl | rfl, hu⟩
        · exact absurd hu hwl
        · rfl
      exact (Finset.card_le_card this).trans (by simp)
  · -- `v = tail(e)`: the new record is `e ↦ f`
    simp only [if_true] at habs hf3
    have hvt : v = e.1.tail := hperm.1 rfl
    have hrecs : recs J.2 = insert (e.1, f.1) (recs I.2) := by
      show recs (addRec I.2 b e f) = _
      exact recs_addRec I.2 b e f habs hf2
    have hwl : f.1.head n ∉ logVerts I := fun h => hf3 (logVerts_sub_supp I h)
    have hne : v ≠ f.1.head n := fun h => hf3 (h ▸ hvsupp)
    refine ⟨v, f.1.head n, hne, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hwl (mem_logVerts_of I v (f.1.head n) h)
    · show logEdgesOf n (recs J.2) = _
      rw [hrecs]
      unfold logEdges logEdgesOf
      rw [Finset.image_insert, ← hvt]
    · have : ({v, f.1.head n} : Finset ℕ) ∩ supp I = {v} := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · rfl
          · exact absurd hu hf3
        · rintro rfl; exact ⟨Or.inl rfl, hvsupp⟩
      rw [this, Finset.card_singleton]
    · have : ({v, f.1.head n} : Finset ℕ) ∩ logVerts I ⊆ {v} := by
        intro u hu
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with ⟨rfl | rfl, hu⟩
        · rfl
        · exact absurd hu hwl
      exact (Finset.card_le_card this).trans (by simp)
