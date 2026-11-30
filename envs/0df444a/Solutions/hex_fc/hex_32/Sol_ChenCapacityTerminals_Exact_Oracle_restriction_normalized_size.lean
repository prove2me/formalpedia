-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.restriction_normalized_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:32.938127+00:00
-- url     : https://prove2.me/submissions/8d473cf6-8885-4fdd-a4d3-c585af20dc6b

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTNormSize

lemma head_count (V : Finset ℕ) (l : List Arc) :
    (V.sum fun v => (l.filter fun e => e.head = v).length) =
      (l.filter fun e => e.head ∈ V).length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 : ∀ v, ((e :: l).filter fun e => e.head = v).length =
        (if e.head = v then 1 else 0) + (l.filter fun e => e.head = v).length := by
      intro v
      by_cases h : e.head = v
      · simp [h]; omega
      · simp [h]
    rw [sum_congr rfl (fun v _ => h1 v), sum_add_distrib, ih, sum_ite_eq]
    by_cases h : e.head ∈ V
    · simp [h]; omega
    · simp [h]

lemma ceil_mul (a M : ℕ) (hM : 0 < M) : a ≤ M * ((a + M - 1) / M) := by
  have h1 := Nat.div_add_mod (a + M - 1) M
  have h2 := Nat.mod_lt (a + M - 1) hM
  omega

lemma ceil_upper (a M : ℕ) : M * ((a + M - 1) / M) ≤ a + M - 1 := Nat.mul_div_le _ _

end CCTNormSize

open CCTNormSize in
theorem solution (G : Network) (r : ℕ) (C : Finset ℕ) (hrC : r ∉ C) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root r
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    let n : ℕ := G.vertices.card
    let M : ℕ := G.size
    -- total normalized mass a(V) is at most 3n ...
    (G.vertices.sum fun v => normalizedMass G r v) ≤ 3 * n ∧
    -- ... a restriction has normalized size s(D|C) ≤ 1 + a(C) ...
    normalizedSize n M R ≤ 1 + (mass (normalizedMass G r) C : ℝ) ∧
    -- ... and a temporary sink arc costs n / M ≤ 1
    (n : ℝ) / M ≤ 1 := by
  intro R n M
  have hMn : n ≤ M := by show G.vertices.card ≤ G.vertices.card + G.arcs.length; omega
  have hcnt : (G.vertices.sum fun v => indegree G v) ≤ G.arcs.length := by
    unfold indegree
    rw [head_count]
    exact List.length_filter_le _ _
  refine ⟨?_, ?_, ?_⟩
  · -- every mass is at most 1 + ceil(n deg / M); sum the ceilings
    by_cases hM : M = 0
    · have : n = 0 := by omega
      have hV0 : G.vertices = ∅ := card_eq_zero.mp this
      simp [hV0]
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hle : ∀ v ∈ G.vertices, normalizedMass G r v ≤
        1 + (n * indegree G v + M - 1) / M := by
      intro v _
      unfold normalizedMass
      split_ifs <;> simp [n, M]
    have hsum := sum_le_sum hle
    rw [sum_add_distrib] at hsum
    have hc : M * (G.vertices.sum fun v => (n * indegree G v + M - 1) / M) ≤ 2 * n * M := by
      rw [mul_sum]
      calc (G.vertices.sum fun v => M * ((n * indegree G v + M - 1) / M))
          ≤ G.vertices.sum fun v => (n * indegree G v + M) := by
            apply sum_le_sum; intro v _
            have := ceil_upper (n * indegree G v) M; omega
        _ = n * (G.vertices.sum fun v => indegree G v) + n * M := by
            rw [sum_add_distrib, ← mul_sum, sum_const]; simp [n]
        _ ≤ n * M + n * M := by
            have : (G.vertices.sum fun v => indegree G v) ≤ M := by
              show _ ≤ G.vertices.card + G.arcs.length; omega
            have := Nat.mul_le_mul_left n this; omega
        _ = 2 * n * M := by ring
    have hc' : (G.vertices.sum fun v => (n * indegree G v + M - 1) / M) ≤ 2 * n := by
      have : M * (G.vertices.sum fun v => (n * indegree G v + M - 1) / M) ≤ M * (2 * n) := by
        rw [mul_comm M (2 * n)]; exact hc
      exact Nat.le_of_mul_le_mul_left this hMpos
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    show _ ≤ 3 * G.vertices.card
    have : G.vertices.card = n := rfl
    omega
  · -- vertices: |insert r C| ≤ 1 + |C|; arcs: counted at their heads in C
    have hvert : (R.vertices.card : ℝ) ≤ 1 + C.card := by
      have := card_insert_le r C
      show ((insert r C).card : ℝ) ≤ 1 + C.card
      exact_mod_cast (by omega : (insert r C).card ≤ 1 + C.card)
    have harcs : R.arcs.length = C.sum fun v => indegree G v := by
      show ((G.arcs.filter (fun e => e.head ∈ C)).map _).length = _
      rw [List.length_map]
      unfold indegree
      rw [head_count]
    have hmass : (mass (normalizedMass G r) C : ℝ) =
        C.sum fun v => ((1 + (n * indegree G v + M - 1) / M : ℕ) : ℝ) := by
      unfold mass
      push_cast
      apply sum_congr rfl
      intro v hv
      have hvr : v ≠ r := fun h => hrC (h ▸ hv)
      unfold normalizedMass
      rw [if_neg hvr]
      push_cast
      rfl
    unfold normalizedSize
    rw [harcs, hmass]
    push_cast
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
    have hterm : ∀ v ∈ C, (n : ℝ) / M * (indegree G v : ℝ) ≤
        (((n * indegree G v + M - 1) / M : ℕ) : ℝ) := by
      intro v _
      by_cases hM : M = 0
      · simp [hM]
      have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      have := ceil_mul (n * indegree G v) M (Nat.pos_of_ne_zero hM)
      have h' : ((n * indegree G v : ℕ) : ℝ) ≤ ((M * ((n * indegree G v + M - 1) / M) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    have := sum_le_sum hterm
    linarith
  · by_cases hM : M = 0
    · simp [hM]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    rw [div_le_one hMpos]
    exact_mod_cast hMn
