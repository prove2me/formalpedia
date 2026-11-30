-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.one_group_single_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:36.228849+00:00
-- url     : https://prove2.me/submissions/83fda34e-3573-4810-bddc-be06835a6e9a

import Theorems.hex_0c.hex_37.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_min_cut

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (q : ℕ) (hq : q ∈ G.vertices) (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {q})
    (U : ℝ) (hU : 0 ≤ U) :
    -- the supersink z and the augmented network D with an arc t → z of capacity U per t ∈ J
    let z : ℕ := dummy G
    let D : Network := ⟨insert z G.vertices, G.arcs ++ J.toList.map fun t => ⟨t, z, U⟩⟩
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (B : Finset ℕ),
      -- one q-to-z flow in D of value val ...
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight D {u} {v}) ∧
      (∀ v ∈ D.vertices, v ≠ q → v ≠ z →
        (D.vertices.sum fun u => g u v) - (D.vertices.sum fun w => g v w) = 0) ∧
      (D.vertices.sum fun u => g u z) - (D.vertices.sum fun w => g z w) = val ∧
      -- ... whose minimum cut has ordinary sink vertices B ...
      B ⊆ G.vertices \ {q} ∧ cut D (insert z B) = val ∧
      -- ... and B minimizes f(X) - U |J ∩ X| over all sets of nonroots (Lemma 3.1)
      (∀ X ⊆ G.vertices \ {q},
        cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) ∧
      -- part 3 of Lemma 3.1
      cut G B ≤ U * (J ∩ B).card ∧
      ∀ (b : ℕ → ℕ) (η : ℝ), 0 < η → Conditioned G q b η →
        (mass b B : ℝ) ≤ U / η * (J ∩ B).card := by
  intro z D
  have hzV : z ∉ G.vertices := by
    intro hz
    have : z ≤ G.vertices.sup id := le_sup (f := id) hz
    simp only [z, dummy] at this
    omega
  have hJV : ∀ t ∈ J, t ∈ G.vertices := fun t ht => (mem_sdiff.mp (hJ ht)).1
  have hDV : D.Valid := by
    intro e he
    simp only [D, List.mem_append, List.mem_map, mem_toList] at he
    rcases he with he | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hV e he
      exact ⟨mem_insert_of_mem h1, mem_insert_of_mem h2, h3⟩
    · exact ⟨mem_insert_of_mem (hJV t ht), mem_insert_self _ _, hU⟩
  have hDloop : ∀ e ∈ D.arcs, e.tail ≠ e.head := by
    intro e he
    simp only [D, List.mem_append, List.mem_map, mem_toList] at he
    rcases he with he | ⟨t, ht, rfl⟩
    · exact hloop e he
    · intro h
      have h' : t = z := h
      exact hzV (h' ▸ hJV t ht)
  have hqz : q ≠ z := fun h => hzV (h ▸ hq)
  -- the augmented cut identity
  have hcutD : ∀ X ⊆ G.vertices,
      cut D (insert z X) = cut G X + U * (J \ X).card := by
    intro X hX
    unfold cut weight
    simp only [D, List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro e he
      obtain ⟨h1, h2, -⟩ := hV e he
      have ht : e.tail ≠ z := fun h => hzV (h ▸ h1)
      have hh : e.head ≠ z := fun h => hzV (h ▸ h2)
      simp only [mem_sdiff, mem_insert, ht, hh, false_or, h1, true_and]
    · rw [Finset.sum_map_toList]
      simp only [Function.comp, mem_sdiff, mem_insert, true_or, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have hf : J.filter (fun a => (a = z ∨ a ∈ G.vertices) ∧ ¬(a = z ∨ a ∈ X)) = J \ X := by
        ext t
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨htJ, -, h⟩
          exact ⟨htJ, fun htX => h (Or.inr htX)⟩
        · rintro ⟨htJ, htX⟩
          refine ⟨htJ, Or.inr (hJV t htJ), ?_⟩
          rintro (h | h)
          · exact hzV (h ▸ hJV t htJ)
          · exact htX h
      rw [hf]
  obtain ⟨val, g, Y, hbd, hcons, hval, ⟨⟨hYV, -, hqY⟩, hzY⟩, hcutY, hmin⟩ :=
    Oracle.pair_max_flow_min_cut D hDV hDloop q z (mem_insert_of_mem hq) (mem_insert_self _ _) hqz
  set B := Y.erase z with hB
  have hBV : B ⊆ G.vertices \ {q} := by
    intro v hv
    rw [mem_erase] at hv
    have := hYV hv.2
    rw [mem_insert] at this
    rcases this with h | h
    · exact absurd h hv.1
    · rw [mem_sdiff, mem_singleton]
      exact ⟨h, fun hvq => hqY (hvq ▸ hv.2)⟩
  have hYB : insert z B = Y := insert_erase hzY
  have hcard : ∀ X : Finset ℕ, ((J \ X).card : ℝ) = J.card - (J ∩ X).card := by
    intro X
    rw [← card_sdiff_add_card_inter J X]
    push_cast
    ring
  have hBmin : ∀ X ⊆ G.vertices \ {q},
      cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card := by
    intro X hX
    have hXV : X ⊆ G.vertices := fun x hx => (mem_sdiff.mp (hX hx)).1
    have hside : PairSide D q z (insert z X) := by
      refine ⟨⟨?_, ⟨z, mem_insert_self _ _⟩, ?_⟩, mem_insert_self _ _⟩
      · intro v hv
        rw [mem_insert] at hv ⊢
        rcases hv with h | h
        · exact Or.inl h
        · exact Or.inr (hXV h)
      · rw [mem_insert]
        rintro (h | h)
        · exact hqz h
        · exact (mem_sdiff.mp (hX h)).2 (mem_singleton_self q)
    have h1 := hmin _ hside
    rw [← hcutY, ← hYB, hcutD B (fun v hv => (mem_sdiff.mp (hBV hv)).1), hcutD X hXV,
      hcard, hcard] at h1
    linarith
  have hempty : cut G ∅ = 0 := by
    unfold cut weight
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    simp
  have hB3 : cut G B ≤ U * (J ∩ B).card := by
    have := hBmin ∅ (empty_subset _)
    rw [hempty] at this
    simp at this
    linarith
  refine ⟨val, g, B, hbd, hcons, hval, hBV, by rw [hYB, hcutY], hBmin, hB3, ?_⟩
  intro b η hη hcond
  have := hcond B hBV
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith
