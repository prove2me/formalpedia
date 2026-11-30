-- Prove2me | solution 1 for FunctionAlgebras.closure_iff_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:02:36.089219+00:00
-- url     : https://prove2.me/submissions/85e00d8d-de1f-4a4c-b8b9-061c8acb6a03

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof (Baker–Pixley 1975, Lemma 3.1).
* (a) ⇔ (b): membership in `⋂₀ {R | R ∈ Inv C k ∧ ∀ j, M j ∈ R}` says exactly that `f(M)` lies
  in every `k`-ary invariant containing the rows of `M`.
* (c) ⇒ (a): given `R ∈ Inv C k` and `M` with rows in `R` and columns in `D`, the set `E` of
  columns has at most `k` points, so some `p ∈ C n` agrees with `f` on `E`. Then
  `f(M) = p(M) ∈ R`, since `p` preserves `R`.
* (a) ⇒ (c): let `E ⊆ D` have at most `k` points. If `E = ∅`, a projection (`n > 0`)
  interpolates. Otherwise list `E` as columns `col 0, …, col (k-1)` (repeating a point of `E`
  to fill up to `k`), and take `R = {(g(col i))_i : g ∈ C n} ⊆ A^k`. `R ∈ Inv C k` by clone
  composition, the rows `(col i j)_i` of the matrix are in `R` (projections), and its columns
  lie in `D`. By (a), `(f(col i))_i ∈ R`, i.e. some `g ∈ C n` agrees with `f` on every column,
  hence on `E`.
-/

section

universe u

open FunctionAlgebras

theorem interp_of_closed {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C)
    {n k : ℕ} (hn : 0 < n) (f : (Fin n → A) → A) (D : Set (Fin n → A))
    (h1 : ∀ R ∈ Inv C k, ∀ M : Fin n → Fin k → A, (∀ j, M j ∈ R) →
      (∀ i, (fun j => M j i) ∈ D) → (fun i => f (fun j => M j i)) ∈ R) :
    ∀ E : Finset (Fin n → A), (↑E : Set (Fin n → A)) ⊆ D → E.card ≤ k →
      Interpolates C f ↑E := by
  classical
  intro E hED hEk
  rcases E.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨fun x => x ⟨0, hn⟩, hC.1 n _, by simp⟩
  let col : Fin k → Fin n → A := fun i =>
    if h : (i : ℕ) < E.card then (E.equivFin.symm ⟨i, h⟩ : Fin n → A) else x0
  have hcolE : ∀ i, col i ∈ E := by
    intro i
    simp only [col]
    split_ifs
    · exact (E.equivFin.symm _).2
    · exact hx0
  have hcolsurj : ∀ x ∈ E, ∃ i, col i = x := by
    intro x hx
    refine ⟨⟨E.equivFin ⟨x, hx⟩, by have := (E.equivFin ⟨x, hx⟩).2; omega⟩, ?_⟩
    simp [col]
  let R : Set (Fin k → A) := {r | ∃ g ∈ C n, ∀ i, r i = g (col i)}
  have hR : R ∈ Inv C k := by
    intro m p hp rows hrows
    choose g hgC hg using hrows
    refine ⟨fun x => p (fun j => g j x), hC.2 _ _ p g hp hgC, fun i => ?_⟩
    simp only [hg]
  obtain ⟨g, hgC, hg⟩ := h1 R hR (fun j i => col i j)
    (fun j => ⟨fun x => x j, hC.1 n j, fun _ => rfl⟩) (fun i => hED (hcolE i))
  refine ⟨g, hgC, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := hcolsurj x hx
  exact (hg i).symm

theorem solution {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (f : (Fin n → A) → A) (D : Set (Fin n → A)) :
    List.TFAE
      [∀ R ∈ FunctionAlgebras.Inv C k, ∀ M : Fin n → Fin k → A, (∀ j, M j ∈ R) →
          (∀ i, (fun j => M j i) ∈ D) → (fun i => f (fun j => M j i)) ∈ R,
        ∀ M : Fin n → Fin k → A, (∀ i, (fun j => M j i) ∈ D) →
          (fun i => f (fun j => M j i)) ∈ ⋂₀ {R | R ∈ FunctionAlgebras.Inv C k ∧ ∀ j, M j ∈ R},
        ∀ E : Finset (Fin n → A), (↑E : Set (Fin n → A)) ⊆ D → E.card ≤ k →
          FunctionAlgebras.Interpolates C f ↑E] := by
  classical
  refine List.tfae_cons_cons.2 ⟨?h12, List.tfae_cons_cons.2 ⟨?h23, List.tfae_singleton _⟩⟩
  case h12 =>
    constructor
    · intro h M hD
      exact Set.mem_sInter.2 fun R ⟨hR, hM⟩ => h R hR M hM hD
    · intro h R hR M hM hD
      exact Set.mem_sInter.1 (h M hD) R ⟨hR, hM⟩
  case h23 =>
    refine ⟨fun h2 => interp_of_closed C hC hn f D fun R hR M hM hD =>
      Set.mem_sInter.1 (h2 M hD) R ⟨hR, hM⟩, ?_⟩
    intro h3 M hD
    refine Set.mem_sInter.2 fun R ⟨hR, hM⟩ => ?_
    let E : Finset (Fin n → A) := Finset.univ.image (fun i => fun j => M j i)
    obtain ⟨p, hpC, hp⟩ := h3 E
      (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact hD i)
      (Finset.card_image_le.trans (by simp))
    have hpR := hR n p hpC M hM
    have heq : (fun i => f (fun j => M j i)) = (fun i => p (fun j => M j i)) :=
      funext fun i => (hp _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
    rw [heq]
    exact hpR

end
