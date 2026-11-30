-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.supporters_pay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:15.777142+00:00
-- url     : https://prove2.me/submissions/dccef4c8-7f17-432d-b2ca-6b9ca6202f62

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (hG : G.Valid) (X : Finset ℕ) (S : List Arc) (hS : S.Sublist G.arcs)
    (hin : ∀ a ∈ S, a.tail ∈ G.vertices \ X ∧ a.head ∈ X) :
    -- distinct arc records entering X contribute their whole capacity to the cut ...
    (S.map Arc.capacity).sum ≤ cut G X ∧
    -- ... so 16 d supporter arcs of capacity e = ⌊λ/(16d)⌋ + 1 entering a pair cost more than λ
    (∀ d e lam : ℕ, 0 < d → S.length = 16 * d → (∀ a ∈ S, a.capacity = (e : ℝ)) →
      e = lam / (16 * d) + 1 → (lam : ℝ) < cut G X) := by
  classical
  have h1 : (S.map Arc.capacity).sum ≤ cut G X := by
    unfold cut weight
    set f : Arc → ℝ := fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0
    have hmap : S.map Arc.capacity = S.map f := by
      apply List.map_congr_left
      intro a ha
      simp only [f, if_pos (hin a ha)]
    rw [hmap]
    refine (hS.map f).sum_le_sum ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [f]
    split_ifs
    · exact (hG a ha).2.2
    · exact le_refl 0
  refine ⟨h1, ?_⟩
  intro d e lam hd hlen hcap he
  have hrep : S.map Arc.capacity = List.replicate S.length (e : ℝ) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hcap a ha
  rw [hrep, List.sum_replicate, hlen, nsmul_eq_mul] at h1
  have hlt : lam < 16 * d * (lam / (16 * d) + 1) := Nat.lt_mul_div_succ lam (by omega)
  rw [← he] at hlt
  have : (lam : ℝ) < ((16 * d : ℕ) : ℝ) * (e : ℝ) := by exact_mod_cast hlt
  linarith
