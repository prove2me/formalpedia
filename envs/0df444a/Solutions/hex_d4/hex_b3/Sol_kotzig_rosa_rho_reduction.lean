-- Prove2me | solution 1 for kotzig_rosa_rho_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:39.029796+00:00
-- url     : https://prove2.me/submissions/a3680a38-25b6-49be-bb90-08e726c45280

import Mathlib

open SimpleGraph

theorem solution
    (h1 : ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
      ∀ n : ℕ, T.edgeSet.ncard = n →
      (∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
        Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
          (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
      ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst))
    (h2 : ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
      ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
        Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
          (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
      ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst)) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n),
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  have rho_decomposition : ∀ {V : Type} [Finite V] (T : SimpleGraph V)
      (n : ℕ) (hn : T.edgeSet.ncard = n) (e : V ↪ Fin (2 * n + 1))
      (_ : Function.Injective (fun d : T.Dart => e d.snd - e d.fst)),
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
    intro V _ T n hn e hi
    classical
    let : Fintype V := Fintype.ofFinite V
    let δ : T.Dart → {d : Fin (2 * n + 1) // d ≠ 0} :=
      fun a => ⟨e a.snd - e a.fst, sub_ne_zero.mpr (fun h => a.snd_ne_fst (e.injective h))⟩
    have hδi : Function.Injective δ := fun x y h => hi (congrArg Subtype.val h)
    have hcard₁ : Fintype.card T.Dart = 2 * n := by
      rw [T.dart_card_eq_twice_card_edges, ← hn, Set.ncard_eq_toFinset_card']
      rfl
    have hcard₂ : Fintype.card {d : Fin (2 * n + 1) // d ≠ 0} = 2 * n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp
    have hδs : Function.Surjective δ :=
      ((Fintype.bijective_iff_injective_and_card δ).mpr
        ⟨hδi, hcard₁.trans hcard₂.symm⟩).surjective
    have hg : ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ e v - e u = d := by
      intro d hd
      obtain ⟨x, hx⟩ := hδs ⟨d, hd⟩
      exact ⟨x.fst, x.snd, x.adj, congrArg Subtype.val hx⟩
    let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
      ⟨fun v => e v + i, fun _ _ h => e.injective (add_right_cancel h)⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i v
      change e v + i = e v + 0 + i
      simp
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      induction x using Sym2.ind with
      | h p q =>
        rw [mem_edgeSet, map_adj] at hx₁ hx₂
        obtain ⟨u, v, huv, rfl, rfl⟩ := hx₁
        obtain ⟨u', v', huv', hu, hv⟩ := hx₂
        change e u' + j = e u + i at hu
        change e v' + j = e v + i at hv
        have hd : δ ⟨(u, v), huv⟩ = δ ⟨(u', v'), huv'⟩ := by
          apply Subtype.ext
          change e v - e u = e v' - e u'
          calc
            e v - e u = (e v + i) - (e u + i) := by abel
            _ = (e v' + j) - (e u' + j) := by rw [hu, hv]
            _ = e v' - e u' := by abel
        have he := congrArg (fun d : T.Dart => d.fst) (hδi hd)
        change u = u' at he
        rw [← he] at hu
        exact hij (add_left_cancel hu).symm
    · ext p q
      simp only [iSup_adj, top_adj]
      constructor
      · rintro ⟨i, hi⟩
        exact (T.map (f i)).ne_of_adj hi
      · intro hpq
        obtain ⟨u, v, huv, hd⟩ := hg (q - p) (sub_ne_zero.mpr hpq.symm)
        refine ⟨p - e u, ?_⟩
        rw [map_adj]
        refine ⟨u, v, huv, ?_, ?_⟩
        · change e u + (p - e u) = p
          abel
        · change e v + (p - e u) = q
          calc
            e v + (p - e u) = (e v - e u) + p := by abel
            _ = q := by rw [hd]; abel
  intro V _ T hT n hn
  by_cases hs : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
        (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
        (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))
  · obtain ⟨e, he⟩ := h1 T hT n hn hs
    exact rho_decomposition T n hn e he
  · obtain ⟨e, he⟩ := h2 T hT n hn hs
    exact rho_decomposition T n hn e he
