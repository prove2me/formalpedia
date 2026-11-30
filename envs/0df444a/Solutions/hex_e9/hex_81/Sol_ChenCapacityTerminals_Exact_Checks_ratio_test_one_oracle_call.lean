-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Checks.ratio_test_one_oracle_call
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:34.366817+00:00
-- url     : https://prove2.me/submissions/8339857e-ee4d-4f20-982f-a91a6a4d4fbf

import Theorems.hex_30.hex_a7.Thm_ChenCapacityTerminals_Exact_Checks_ratio_objective_one_cut
import Theorems.hex_c0.hex_be.Thm_ChenCapacityTerminals_Exact_Checks_ratio_certificate
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma rto_cut_nonneg (G : Network) (hV : G.Valid) (X : Finset ℕ) : 0 ≤ cut G X := by
  unfold cut weight
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact (hV a ha).2.2
  · exact le_rfl

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (G : Network) (hV : G.Valid)
    (r z : ℕ) (hr : r ∈ G.vertices) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    let H : Network := ⟨insert z G.vertices,
      G.arcs.map (fun e => ⟨e.tail, e.head, q * e.capacity⟩) ++
        (G.vertices \ {r}).toList.map fun v => ⟨v, z, p * b v⟩⟩
    -- one oracle call on H; remove z from its r--z shore
    let Y : Finset ℕ := (O ⟨H, r, z⟩).shore.erase z
    -- a negative objective exhibits a positive-mass rooted side of ratio below p/q ...
    (q * cut G Y - p * mass b Y < 0 →
      RootSide G r Y ∧ 0 < mass b Y ∧ cut G Y / mass b Y < p / q) ∧
    -- ... and a nonnegative one certifies that p/q is at most every ratio f(X)/b(X)
    (0 ≤ q * cut G Y - p * mass b Y →
      ∀ X, RootSide G r X → 0 < mass b X → p / q ≤ cut G X / mass b X) := by
  intro H Y
  have hHV : H.Valid := by
    intro e he
    simp only [H, List.mem_append, List.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hV a ha
      exact ⟨mem_insert_of_mem h1, mem_insert_of_mem h2, mul_nonneg hq.le h3⟩
    · have hv' := (mem_sdiff.1 (Finset.mem_toList.1 hv)).1
      exact ⟨mem_insert_of_mem hv', mem_insert_self _ _, mul_nonneg hp (Nat.cast_nonneg _)⟩
  have hrz : r ≠ z := fun h => hz (h ▸ hr)
  have hQ : (⟨H, r, z⟩ : ExactQuery).Valid :=
    ⟨hHV, mem_insert_of_mem hr, mem_insert_self _ _, hrz⟩
  have hopt : OptimalPair H r z (O ⟨H, r, z⟩).shore :=
    flowCutAnswer_optimal H r z _ _ (hO _ hQ).2
  obtain ⟨-, hro⟩ := Checks.ratio_objective_one_cut G hV r z hz b p q
  obtain ⟨hsub, hmin⟩ := hro _ hopt
  obtain ⟨hcneg, ⟨hiff, -⟩, -⟩ := Checks.ratio_certificate G hV r b p q hq
  refine ⟨fun hneg => ?_, fun hnn X hX hm => ?_⟩
  · have hc := rto_cut_nonneg G hV Y
    have hm : 0 < mass b Y := by
      rcases Nat.eq_zero_or_pos (mass b Y) with h0 | h0
      · rw [h0] at hneg; simp at hneg; nlinarith
      · exact h0
    have hne : Y.Nonempty := by
      rcases Y.eq_empty_or_nonempty with h | h
      · rw [h] at hm; simp [mass] at hm
      · exact h
    have hside : RootSide G r Y :=
      ⟨fun v hv => (mem_sdiff.1 (hsub hv)).1, hne,
        fun h => (mem_sdiff.1 (hsub h)).2 (mem_singleton_self r)⟩
    exact ⟨hside, hm, hcneg Y hside hm hneg⟩
  · have hall : ∀ X, RootSide G r X → 0 ≤ q * cut G X - p * mass b X := by
      intro X hX
      have hXs : X ⊆ G.vertices \ {r} := fun v hv =>
        mem_sdiff.2 ⟨hX.1 hv, by simp only [mem_singleton]; rintro rfl; exact hX.2.2 hv⟩
      exact le_trans hnn (hmin X hXs)
    exact hiff hall X hX hm
