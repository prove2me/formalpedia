-- Prove2me | solution 1 for MSTCuts2027.Parallel.recursion_levels
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:35:37.505942+00:00
-- url     : https://prove2.me/submissions/c9eed268-3ac8-43b7-8ae3-94429302e0d7

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms

open MSTCuts2027.Parallel

private theorem split_props (p : ℕ × ℕ) (hp : p.1 ≤ p.2) :
    (∀ c ∈ splitBlock p, p.1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ p.2 ∧
      (c.2 - c.1) * 2 ≤ p.2 - p.1 + 1) ∧
    (splitBlock p).Pairwise (fun a b => a.2 ≤ b.1) := by
  unfold splitBlock
  split_ifs with h
  · simp
  · refine ⟨?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · simp

private theorem levels_ordered (n : ℕ) : ∀ k,
    (∀ p ∈ subproblemLevel n k, p.1 ≤ p.2) ∧
      (subproblemLevel n k).Pairwise (fun p q => p.2 ≤ q.1) := by
  intro k
  induction k with
  | zero => simp [subproblemLevel]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [subproblemLevel]
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [List.mem_flatMap] at hc
      obtain ⟨p, hp, hc⟩ := hc
      exact ((split_props p (h1 p hp)).1 c hc).2.1
    · rw [List.pairwise_flatMap]
      refine ⟨fun p hp => (split_props p (h1 p hp)).2, ?_⟩
      refine h2.imp_of_mem ?_
      intro p q hp hq hpq x hx y hy
      have := (split_props p (h1 p hp)).1 x hx
      have := (split_props q (h1 q hq)).1 y hy
      omega

private theorem levels_size (n : ℕ) : ∀ k, ∀ p ∈ subproblemLevel n k,
    (p.2 - p.1) * 2 ^ k + 1 ≤ n + 2 ^ k := by
  intro k
  induction k with
  | zero => intro p hp; simp [subproblemLevel] at hp; subst hp; simp
  | succ k ih =>
    intro c hc
    simp only [subproblemLevel] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨p, hp, hc⟩ := hc
    have hle := (levels_ordered n k).1 p hp
    have h := ((split_props p hle).1 c hc).2.2.2
    have hk := ih p hp
    have h2 : (c.2 - c.1) * 2 * 2 ^ k ≤ (p.2 - p.1 + 1) * 2 ^ k := Nat.mul_le_mul_right _ h
    have e1 : (c.2 - c.1) * 2 ^ (k + 1) = (c.2 - c.1) * 2 * 2 ^ k := by rw [pow_succ]; ring
    have e2 : (p.2 - p.1 + 1) * 2 ^ k = (p.2 - p.1) * 2 ^ k + 2 ^ k := by ring
    have e3 : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega

theorem solution :
    ∃ c : ℕ, ∀ n : ℕ,
      (∀ k, (subproblemLevel n k).Pairwise fun p q =>
        Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) ∧
      (2 ≤ n → ∀ k, subproblemLevel n k ≠ [] → k ≤ c * Nat.clog 2 n) := by
  refine ⟨1, fun n => ⟨fun k => ?_, fun _ k hk => ?_⟩⟩
  · refine (levels_ordered n k).2.imp fun {p q} h => ?_
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico] at hx hx'
    omega
  · rcases k with _ | k
    · omega
    · simp only [subproblemLevel] at hk
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hk
      rw [List.mem_flatMap] at hc
      obtain ⟨p, hp, hc⟩ := hc
      have hbig : 2 < p.2 - p.1 := by
        by_contra h
        unfold splitBlock at hc
        rw [if_pos (by omega)] at hc
        simp at hc
      have hs := levels_size n k p hp
      have : 3 * 2 ^ k + 1 ≤ n + 2 ^ k := by
        have := Nat.mul_le_mul_right (2 ^ k) (show 3 ≤ p.2 - p.1 by omega)
        omega
      have hlt : 2 ^ (k + 1) < n := by rw [pow_succ]; omega
      have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 hlt
      omega
