-- Prove2me | solution 1 for WangZeng2026.card_ge_of_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:18:00.705867+00:00
-- url     : https://prove2.me/submissions/0b50d019-8917-4701-b427-bfcd088e3978

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib
namespace WangZeng2026

open Finset

theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (hl : Loopless D) (ha : ∀ x y, D x y → ¬ D y x) (S : Finset V)
    (hS : S.Nonempty) (d : ℕ) (hd : MinOutGE D S d) : 2 * d + 1 ≤ S.card := by
  classical
  set A := (S ×ˢ S).filter (fun p : V × V => D p.1 p.2) with hA
  have hc : A.card = ∑ v ∈ S, outIn D v S := by
    simp only [hA, Finset.card_filter, Finset.sum_product, outIn]
  have h1 : S.card * d ≤ A.card := by
    rw [hc]
    calc S.card * d = ∑ v ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun v hv => hd v hv)
  have h2 : 2 * A.card ≤ S.card * S.card - S.card := by
    have hsw : (A.image Prod.swap).card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
    have hdisj : Disjoint A (A.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨q, hq, rfl⟩ := h2
      rw [hA, Finset.mem_filter] at h1 hq
      exact ha _ _ hq.2 h1.2
    have hsub : A ∪ A.image Prod.swap ⊆ S.offDiag := by
      intro p hp
      rw [Finset.mem_union] at hp
      rw [Finset.mem_offDiag]
      rcases hp with hp | hp
      · rw [hA, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, fun h => hl p.1 (by have := hp.2; rwa [← h] at this)⟩
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [hA, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨hq.1.2, hq.1.1, fun h => hl q.1 (by have := hq.2; have h' : q.2 = q.1 := h; rwa [h'] at this)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hsw, Finset.offDiag_card] at this
    omega
  have hpos : 0 < S.card := hS.card_pos
  have h3 : S.card * (2 * d) ≤ S.card * (S.card - 1) := by
    calc S.card * (2 * d) = 2 * (S.card * d) := by ring
    _ ≤ 2 * A.card := by omega
    _ ≤ S.card * S.card - S.card := h2
    _ = S.card * (S.card - 1) := by rw [Nat.mul_sub, mul_one]
  have := Nat.le_of_mul_le_mul_left h3 hpos
  omega

end WangZeng2026

