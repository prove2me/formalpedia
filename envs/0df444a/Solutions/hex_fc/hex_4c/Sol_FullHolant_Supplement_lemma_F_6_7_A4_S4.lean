-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_7_A4_S4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:42:41.844976+00:00
-- url     : https://prove2.me/submissions/825b6002-9619-44e5-af6f-40e080e82e78

import Mathlib

set_option autoImplicit false

open Equiv

theorem solution :
    (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2) ∧
    (∀ G : Subgroup (Perm (Fin 4)), G.index = 2 → G = alternatingGroup (Fin 4)) ∧
    (∀ g : Perm (Fin 4), g * g = 1 → g ≠ 1 →
      (g.support.card = 2 ∨ g.support.card = 4) ∧
      (g ∈ alternatingGroup (Fin 4) ↔ g.support.card = 4)) := by
  refine ⟨?_, fun G hG => Perm.eq_alternatingGroup_of_index_eq_two hG, ?_⟩
  · intro H hH
    -- every 3-cycle is a square, hence lies in H; 3-cycles generate A₄
    have hsq : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := fun g => Subgroup.sq_mem_of_index_two hH g
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ -
      have hcl : g ∈ Subgroup.closure {σ : Perm (Fin 4) | σ.IsThreeCycle} := by
        rw [Perm.closure_three_cycles_eq_alternating]; exact hg
      refine Subgroup.closure_induction (p := fun x hx => ∃ h : x ∈ alternatingGroup (Fin 4),
        (⟨x, h⟩ : alternatingGroup (Fin 4)) ∈ H) ?_ ?_ ?_ ?_ hcl |>.elim fun _ h => h
      · intro σ hσ
        have hσA : σ ∈ alternatingGroup (Fin 4) := hσ.mem_alternatingGroup
        refine ⟨hσA, ?_⟩
        have h3 : σ ^ 3 = 1 := by rw [← hσ.orderOf]; exact pow_orderOf_eq_one σ
        have : (⟨σ, hσA⟩ : alternatingGroup (Fin 4)) = (⟨σ, hσA⟩ ^ 2) ^ 2 := by
          apply Subtype.ext
          simp only [SubgroupClass.coe_pow]
          rw [← pow_mul]
          calc σ = σ ^ 3 * σ := by rw [h3, one_mul]
            _ = σ ^ (2 * 2) := by rw [← pow_succ]
        rw [this]; exact hsq _
      · exact ⟨Subgroup.one_mem _, H.one_mem⟩
      · rintro x y - - ⟨hx, hxH⟩ ⟨hy, hyH⟩
        exact ⟨Subgroup.mul_mem _ hx hy, H.mul_mem hxH hyH⟩
      · rintro x - ⟨hx, hxH⟩
        exact ⟨Subgroup.inv_mem _ hx, H.inv_mem hxH⟩
    rw [htop, Subgroup.index_top] at hH
    omega
  · have key : ∀ g : Perm (Fin 4), g * g = 1 → g ≠ 1 →
        (g.support.card = 2 ∨ g.support.card = 4) ∧ (Perm.sign g = 1 ↔ g.support.card = 4) := by
      decide +kernel
    intro g h1 h2
    rw [Perm.mem_alternatingGroup]
    exact key g h1 h2
