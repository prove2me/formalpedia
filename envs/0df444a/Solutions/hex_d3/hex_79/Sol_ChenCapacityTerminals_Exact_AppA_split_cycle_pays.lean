-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.split_cycle_pays
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:29.10916+00:00
-- url     : https://prove2.me/submissions/6f8bfd3e-787e-42d7-a6f6-13dc3846b68d

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (hG : G.Valid) (X : Finset ℕ) :
    -- an arc record entering X from outside contributes its whole capacity to the cut ...
    (∀ e ∈ G.arcs, e.tail ∉ X → e.head ∈ X → e.capacity ≤ cut G X) ∧
    -- ... so if a directed cycle c 0 → c 1 → ⋯ → c (p-1) → c 0 of arcs of capacity B
    -- has a vertex inside X and a vertex outside X, then X pays at least B
    (∀ (p : ℕ) (c : ℕ → ℕ) (B : ℝ),
      (∀ i < p, (⟨c i, c ((i + 1) % p), B⟩ : Arc) ∈ G.arcs) →
      (∃ i < p, c i ∉ X) → (∃ j < p, c j ∈ X) → B ≤ cut G X) := by
  classical
  have h1 : ∀ e ∈ G.arcs, e.tail ∉ X → e.head ∈ X → e.capacity ≤ cut G X := by
    intro e he ht hh
    have hv := hG e he
    unfold cut weight
    have hmem : (if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) ∈
        G.arcs.map (fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have hle := List.single_le_sum (fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact (hG f hf).2.2
      · exact le_refl 0) _ hmem
    rwa [if_pos ⟨Finset.mem_sdiff.mpr ⟨hv.1, ht⟩, hh⟩] at hle
  refine ⟨h1, ?_⟩
  intro p c B harc ⟨i, hip, hi⟩ ⟨j, hjp, hj⟩
  -- find a position whose vertex is outside X and whose successor is inside X
  have hstep : ∃ l < p, c l ∉ X ∧ c ((l + 1) % p) ∈ X := by
    by_contra hno
    push_neg at hno
    have hall : ∀ m, c ((i + m) % p) ∉ X := by
      intro m
      induction m with
      | zero => simpa [Nat.mod_eq_of_lt hip] using hi
      | succ m ih =>
        have := hno ((i + m) % p) (Nat.mod_lt _ (by omega)) ih
        have e : ((i + m) % p + 1) % p = (i + (m + 1)) % p := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        intro hx
        exact this (e ▸ hx)
    have := hall (j + p - i)
    have e : (i + (j + p - i)) % p = j := by
      rw [show i + (j + p - i) = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjp]
    rw [e] at this
    exact this hj
  obtain ⟨l, hlp, hl, hl1⟩ := hstep
  exact h1 _ (harc l hlp) hl hl1
