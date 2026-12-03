-- Prove2me | solution 1 for DiestelGraphTheory.planar_kempe_separated_pair
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:20:06.487212+00:00
-- url     : https://prove2.me/submissions/4632af0c-53a6-4193-a04f-2b684cc178f6

import Theorems.hex_bd.hex_3f.Thm_DiestelGraphTheory_planar_four_neighbor_pairing

open DiestelGraphTheory

theorem solution {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsPlanar G) (v : V) (hv : Nat.card (G.neighborSet v) = 5)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin 5))
    (hUsed : ∀ k : Fin 5, ∃ w : ({v}ᶜ : Set V), G.Adj v w.val ∧ c w = k) :
    ∃ x y : ({v}ᶜ : Set V), G.Adj v x.val ∧ G.Adj v y.val ∧ c x ≠ c y ∧
      ¬ ((G.induce ({v}ᶜ : Set V)).induce {w | c w = c x ∨ c w = c y}).Reachable
        ⟨x, Or.inl rfl⟩ ⟨y, Or.inr rfl⟩ := by
  classical
  let s : Set V := {v}ᶜ
  let H := G.induce s
  let colorIndex : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
  choose w hw hc using fun i : Fin 4 => hUsed (colorIndex i)
  have hinj : Function.Injective w := by
    intro i j h
    exact colorIndex.injective ((hc i).symm.trans ((congrArg (fun a : s => c a) h).trans (hc j)))
  let x : Fin 4 ↪ s := ⟨w, hinj⟩
  have colors {i j : Fin 4} (h : i ≠ j) : c (x i) ≠ c (x j) := by
    change c (w i) ≠ c (w j)
    rw [hc, hc]
    exact colorIndex.injective.ne h
  obtain ⟨σ, hPair⟩ := planar_four_neighbor_pairing G hG v x hw
  have walk_in_colors (a b : s)
      (h : (H.induce {w | c w = c a ∨ c w = c b}).Reachable ⟨a, Or.inl rfl⟩ ⟨b, Or.inr rfl⟩) :
      ∃ p : H.Walk a b, ∀ w ∈ p.support, c w = c a ∨ c w = c b := by
    obtain ⟨p⟩ := h
    let incl := (SimpleGraph.Embedding.induce (G := H) {w | c w = c a ∨ c w = c b}).toHom
    let mapped : H.Walk a b := (p.map incl).copy rfl rfl
    have hSupport : mapped.support = p.support.map incl :=
      (SimpleGraph.Walk.support_copy (p.map incl) rfl rfl).trans
        (SimpleGraph.Walk.support_map incl p)
    refine ⟨mapped, ?_⟩
    intro z hz
    rw [hSupport] at hz
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hz
    have hq' : q.val = z := hq
    exact hq' ▸ q.property
  by_cases h₀ : (H.induce {w | c w = c (x (σ 0)) ∨ c w = c (x (σ 2))}).Reachable
      ⟨x (σ 0), Or.inl rfl⟩ ⟨x (σ 2), Or.inr rfl⟩
  · by_cases h₁ : (H.induce {w | c w = c (x (σ 1)) ∨ c w = c (x (σ 3))}).Reachable
        ⟨x (σ 1), Or.inl rfl⟩ ⟨x (σ 3), Or.inr rfl⟩
    · obtain ⟨p, hp⟩ := walk_in_colors _ _ h₀
      obtain ⟨q, hq⟩ := walk_in_colors _ _ h₁
      obtain ⟨z, hzP, hzQ⟩ := hPair p q
      rcases hp z hzP with h | h <;> rcases hq z hzQ with h' | h'
      · exact (colors (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)) (h.symm.trans h')).elim
      · exact (colors (σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)) (h.symm.trans h')).elim
      · exact (colors (σ.injective.ne (by decide : (2 : Fin 4) ≠ 1)) (h.symm.trans h')).elim
      · exact (colors (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)) (h.symm.trans h')).elim
    · exact ⟨x (σ 1), x (σ 3), hw _, hw _, colors (σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)), h₁⟩
  · exact ⟨x (σ 0), x (σ 2), hw _, hw _, colors (σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)), h₀⟩
