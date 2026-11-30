-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.weighted_marks_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:53.793974+00:00
-- url     : https://prove2.me/submissions/f975d3e2-e98e-456e-8320-c724fe5178dd

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma mt_indeg_sum (l : List Arc) (X : Finset ℕ) :
    (∑ v ∈ X, (l.filter fun e => e.head = v).length) = (l.filter fun e => e.head ∈ X).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ v, ((a :: l).filter fun e => e.head = v).length =
        (if a.head = v then 1 else 0) + (l.filter fun e => e.head = v).length := by
      intro v
      by_cases h : a.head = v
      · simp [List.filter_cons, h]; omega
      · simp [List.filter_cons, h]
    simp only [h1, sum_add_distrib, ih]
    rw [Finset.sum_ite_eq]
    by_cases hX : a.head ∈ X
    · simp [List.filter_cons, hX]; omega
    · simp [List.filter_cons, hX]

theorem mtn_total (G : Network) (r : ℕ) :
    -- the indegree mass b(r) = 1, b(v) = 1 + deg⁻(v) at the nonroots satisfies b(V) ≤ n + m = M ...
    mass (indegreeMass G r) G.vertices ≤ G.size ∧
    -- ... with equality once every arc head is a vertex other than r (arcs into r discarded)
    ((∀ e ∈ G.arcs, e.head ∈ G.vertices ∧ e.head ≠ r) →
      mass (indegreeMass G r) G.vertices = G.size) := by
  have hsplit : mass (indegreeMass G r) G.vertices =
      G.vertices.card + ∑ v ∈ G.vertices.erase r, indegree G v := by
    unfold mass
    have : ∀ v, indegreeMass G r v = 1 + (if v = r then 0 else indegree G v) := by
      intro v; unfold indegreeMass; split_ifs <;> simp
    simp only [this, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext v; simp [mem_erase, and_comm]
  have hle : ∑ v ∈ G.vertices.erase r, indegree G v ≤ G.arcs.length := by
    unfold indegree
    rw [mt_indeg_sum]
    exact List.length_filter_le _ _
  refine ⟨?_, fun hheads => ?_⟩
  · rw [hsplit]; unfold Network.size; omega
  · rw [hsplit]; unfold Network.size
    congr 1
    unfold indegree
    rw [mt_indeg_sum, List.filter_eq_self.2]
    intro e he
    simp only [decide_eq_true_eq, mem_erase]
    exact ⟨(hheads e he).2, (hheads e he).1⟩

theorem solution (G : Network) (r d : ℕ) (hn : 0 < G.vertices.card) (hd : 0 < d) :
    -- with t_d = ⌈M d / n⌉, the mass bound gives b(V) / (t_d + 1) ≤ n / d ...
    (mass (indegreeMass G r) G.vertices : ℝ) / ((separatorThreshold G d : ℝ) + 1) ≤
      (G.vertices.card : ℝ) / d ∧
    -- ... so k marks, each certifying more than t_d mass, number at most n / d
    ∀ k : ℕ, k * (separatorThreshold G d + 1) ≤ mass (indegreeMass G r) G.vertices →
      k * d ≤ G.vertices.card := by
  have hb := (mtn_total G r).1
  set M := G.size with hM
  set n := G.vertices.card with hnn
  set b := mass (indegreeMass G r) G.vertices with hbb
  set t := separatorThreshold G d with ht
  have hceil : M * d ≤ n * t := by
    have h1 := Nat.div_add_mod (M * d + n - 1) n
    have h2 := Nat.mod_lt (M * d + n - 1) hn
    have h3 : t = (M * d + n - 1) / n := by rw [ht]; unfold separatorThreshold; rfl
    rw [h3]; omega
  have hbd : b * d < n * (t + 1) := by
    calc b * d ≤ M * d := Nat.mul_le_mul_right d hb
      _ ≤ n * t := hceil
      _ < n * (t + 1) := by nlinarith
  refine ⟨?_, fun k hk => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hd)]
    have : ((b * d : ℕ) : ℝ) ≤ ((n * (t + 1) : ℕ) : ℝ) := by exact_mod_cast hbd.le
    push_cast at this; linarith
  · by_contra hc
    push_neg at hc
    have : n * (t + 1) < k * d * (t + 1) := Nat.mul_lt_mul_of_pos_right hc (by omega)
    have h2 : k * (t + 1) * d ≤ b * d := Nat.mul_le_mul_right d hk
    nlinarith
