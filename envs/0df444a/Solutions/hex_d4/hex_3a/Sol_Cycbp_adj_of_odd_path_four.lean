-- Prove2me | solution 1 for Cycbp.adj_of_odd_path_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:25:13.642516+00:00
-- url     : https://prove2.me/submissions/619f3263-5e99-461a-8ddd-a6c18961ba4f

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

open Cycbp SimpleGraph

universe u

lemma sub_pf {V : Type u} {G : SimpleGraph V} {f : ℕ → V} {x y : V} {d : ℕ}
    (hu : IsPathFn G (d + 1) f x y) (a m : ℕ) (h : a + m ≤ d) :
    IsPathFn G (m + 1) (fun j => f (a + j)) (f a) (f (a + m)) := by
  refine ⟨by omega, by simp, by simp, ?_, ?_⟩
  · intro i hi
    have := hu.adj (a + i) (by omega)
    simpa [add_assoc] using this
  · intro i j hi hj hij
    have := hu.inj (a + i) (a + j) (by omega) (by omega) hij
    omega

lemma proc_succ {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    proc 4 G (i + 1) = step 4 (proc 4 G i) := by
  simp only [proc, Function.iterate_succ_apply']

theorem solution {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {x y : V} {d i : ℕ}
    (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : d ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by
  induction i generalizing u x y d with
  | zero =>
    have hd1 : d = 1 := by simp at hd; omega
    subst hd1
    have := hu.adj 0 (by omega)
    rw [hu.start] at this
    have h2 := hu.stop
    simp at h2
    rw [h2] at this
    simpa [proc] using this
  | succ n ih =>
    by_cases hle : d ≤ 3 ^ n
    · have := ih hu hodd hle
      rw [proc_succ]
      exact Or.inl this
    · push_neg at hle
      have hT : (3 ^ n) % 2 = 1 := by
        rw [Nat.pow_mod]; simp
      have hd3 : d ≤ 3 * 3 ^ n := by rw [pow_succ] at hd; omega
      set T := 3 ^ n with hTdef
      obtain ⟨a, m, c, ha, hm, hc, ha1, hm1, hc1, haT, hmT, hcT, hsum⟩ :
          ∃ a m c : ℕ, a % 2 = 1 ∧ m % 2 = 1 ∧ c % 2 = 1 ∧ 1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ c ∧
            a ≤ T ∧ m ≤ T ∧ c ≤ T ∧ a + m + c = d := by
        by_cases h1 : T ≤ d - 2
        · by_cases h2 : T ≤ d - T - 1
          · exact ⟨T, T, d - T - T, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨T, d - T - 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨d - 2, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      have e1 := ih (sub_pf hu 0 a (by omega)) ha (by omega)
      have e2 := ih (sub_pf hu a m (by omega)) hm (by omega)
      have e3 := ih (sub_pf hu (a + m) c (by omega)) hc (by omega)
      simp only [Nat.zero_add] at e1
      rw [hu.start] at e1
      have hstop : u (d + 1 - 1) = y := hu.stop
      simp only [Nat.add_sub_cancel] at hstop
      have hy : u (a + m + c) = y := by rw [hsum]; exact hstop
      rw [hy] at e3
      rw [proc_succ]
      right
      have hxy : x ≠ y := by
        intro hxy
        have := hu.inj 0 d (by omega) (by omega) (by rw [hu.start, hxy, ← hstop])
        omega
      refine ⟨hxy, Walk.cons e1 (Walk.cons e2 (Walk.cons e3 Walk.nil)), ?_, by simp⟩
      have i1 : ∀ p q, p < q → q ≤ d → u p ≠ u q := by
        intro p q hpq hq h
        have := hu.inj p q (by omega) (by omega) h
        omega
      have s0 : u 0 = x := hu.start
      rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [← s0]; exact i1 0 a (by omega) (by omega)
      · rw [← s0]; exact i1 0 (a+m) (by omega) (by omega)
      · exact hxy
      · exact i1 a (a+m) (by omega) (by omega)
      · rw [← hy]; exact i1 a (a+m+c) (by omega) (by omega)
      · rw [← hy]; exact ⟨i1 (a+m) (a+m+c) (by omega) (by omega), id⟩
