-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_optimal_reverse_arc_pair_at_most_once
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:42.745138+00:00
-- url     : https://prove2.me/submissions/58f5790c-3734-4fb8-9b71-696d453d34ee

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_3e.hex_2e.Thm_SplitDeliveryVRPTW_Known_exists_optimal_elementary_no_shared_pair

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

theorem Route.mem_of_arcCount_pos (r : Route I) (i j : Fin n) (h : 0 < r.arcCount i j) :
    i ∈ r.visits ∧ j ∈ r.visits := by
  unfold Route.arcCount at h
  obtain ⟨k, hk⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨-, h1, h2⟩ := hk
  exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem Route.arcCount_pair_le_one (r : Route I) (hr : r.visits.Nodup) (i j : Fin n)
    (hij : i ≠ j) : r.arcCount i j + r.arcCount j i ≤ 1 := by
  have key : ∀ x _y : Fin n, ∀ k k' : ℕ, r.visits[k]? = some x → r.visits[k']? = some x → k = k' := by
    intro x y k k' h1 h2
    have hk : k < r.visits.length := (List.getElem?_eq_some_iff.1 h1).1
    have hk' : k' < r.visits.length := (List.getElem?_eq_some_iff.1 h2).1
    rw [List.getElem?_eq_getElem hk] at h1
    rw [List.getElem?_eq_getElem hk'] at h2
    exact (hr.getElem_inj_iff).1 (by rw [Option.some.inj h1, Option.some.inj h2])
  have c1 : ∀ x y : Fin n, r.arcCount x y ≤ 1 := by
    intro x y
    unfold Route.arcCount
    rw [Finset.card_le_one]
    intro k hk k' hk'
    simp only [Finset.mem_filter] at hk hk'
    exact key x y k k' hk.2.1 hk'.2.1
  by_contra hcon
  have h1 : 0 < r.arcCount i j ∧ 0 < r.arcCount j i := by
    have := c1 i j; have := c1 j i; omega
  unfold Route.arcCount at h1
  obtain ⟨k, hk⟩ := Finset.card_pos.1 h1.1
  obtain ⟨k', hk'⟩ := Finset.card_pos.1 h1.2
  simp only [Finset.mem_filter] at hk hk'
  have e1 : k = k' + 1 := key i i k (k' + 1) hk.2.1 hk'.2.2
  have e2 : k + 1 = k' := key j j (k + 1) k' hk.2.2 hk'.2.1
  omega

theorem Solution.arcCount_pair_le_one (S : Solution I) (hel : ∀ f, (S.routes f).visits.Nodup)
    (hsplit : ∀ a b : Fin S.m, a ≠ b → ∀ i j : Fin n,
        i ∈ (S.routes a).visits → i ∈ (S.routes b).visits →
        j ∈ (S.routes a).visits → j ∈ (S.routes b).visits → i = j)
    (i j : Fin n) (hij : i ≠ j) : S.arcCount i j + S.arcCount j i ≤ 1 := by
  unfold Solution.arcCount
  rw [← Finset.sum_add_distrib]
  set A : Fin S.m → ℕ := fun f => (S.routes f).arcCount i j + (S.routes f).arcCount j i
  have hmem : ∀ f, 0 < A f → i ∈ (S.routes f).visits ∧ j ∈ (S.routes f).visits := by
    intro f hf
    rcases Nat.eq_zero_or_pos ((S.routes f).arcCount i j) with h | h
    · have : 0 < (S.routes f).arcCount j i := by simp only [A] at hf; omega
      exact ((S.routes f).mem_of_arcCount_pos j i this).symm
    · exact (S.routes f).mem_of_arcCount_pos i j h
  by_cases hz : ∀ f, A f = 0
  · rw [Finset.sum_eq_zero (fun f _ => hz f)]; omega
  · push Not at hz
    obtain ⟨f0, hf0⟩ := hz
    rw [Fintype.sum_eq_single f0]
    · exact (S.routes f0).arcCount_pair_le_one (hel f0) i j hij
    · intro g hg
      by_contra hA
      have h1 := hmem f0 (Nat.pos_of_ne_zero hf0)
      have h2 := hmem g (Nat.pos_of_ne_zero hA)
      exact hij (hsplit g f0 hg i j h2.1 h1.1 h2.2 h1.2)

theorem ne_of_isArc_cust (I : Instance n) (i j : Fin n) (h : I.IsArc (.cust i) (.cust j)) :
    i ≠ j := by
  rintro rfl
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by simp)
  · exact h rfl

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} (I : Instance n)
    (hTri : I.TriangleInequality) (hFeas : ∃ S : Solution I, S.Feasible) :
    ∃ S : Solution I, S.IsOptimal ∧
      ∀ i j : Fin n, I.IsArc (.cust i) (.cust j) →
        S.arcCount i j + S.arcCount j i ≤ 1 := by
  obtain ⟨S, hS, hel, hsp⟩ := exists_optimal_elementary_no_shared_pair I hTri hFeas
  exact ⟨S, hS, fun i j h => S.arcCount_pair_le_one hel hsp i j (ne_of_isArc_cust I i j h)⟩
