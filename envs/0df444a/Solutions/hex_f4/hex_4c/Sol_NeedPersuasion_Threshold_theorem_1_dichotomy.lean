-- Prove2me | solution 1 for NeedPersuasion.Threshold.theorem_1_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T22:32:04.926225+00:00
-- url     : https://prove2.me/submissions/60146436-148a-4c59-b392-4f635ab1e408

import Mathlib
import Definitions.hex_c2.hex_5f.Def_NeedPersuasion_Threshold_Model

open NeedPersuasion NeedPersuasion.Threshold

namespace P2MHole01_cab04300
theorem solution (M : Model) (hM : M.Standing) (π : ℕ → ℝ) (hπ : π ∈ PiAP M)
  (h : ∀ (m : ℕ), π (m + (1 : ℕ)) < M.lam * π m → π (m + (2 : ℕ)) = M.lamH * π (m + (1 : ℕ))) (j : ℕ)
  (hj : π (j + (1 : ℕ)) = M.lamH * π j) : π (j + (2 : ℕ)) = M.lamH * π (j + (1 : ℕ)) := by
  have hL : 0 < M.lamL := (hM).1
  have hnn : ∀ n, 0 ≤ π n := (hπ).1
  have hrec : ∀ n, M.lamH * π n ≤ π (n + 1) ∧ π (n + 1) ≤ M.lam * π n := (hπ).2.2.1
  have hlam : M.lam = M.lamL + M.lamH := rfl
  by_cases hlt : π (j + 1) < M.lam * π j
  · exact h j hlt
  · have heq : π (j + 1) = M.lam * π j := le_antisymm (hrec j).2 (not_lt.mp hlt)
    have h0 : 0 = M.lamL * π j := by
      have heq2 : M.lamH * π j = M.lam * π j := by rw [← hj, heq]
      calc
        0 = M.lam * π j - M.lamH * π j := by rw [← heq2, sub_self]
        _ = M.lamL * π j := by rw [hlam]; ring
    obtain (hl0 | hj0) := mul_eq_zero.mp (eq_comm.mpr h0)
    · exfalso
      exact ne_of_gt hL hl0
    · have h10 : π (j + 1) = 0 := by rw [heq, hlam, hj0, mul_zero]
      have h20 : π (j + 2) = 0 := by
        have h2le : π (j + 2) ≤ 0 := by
          calc
            π (j + 2) ≤ M.lam * π (j + 1) := (hrec (j + 1)).2
            _ = 0 := by rw [h10, mul_zero]
        exact le_antisymm h2le (hnn (j + 2))
      rw [h20, h10, mul_zero]
end P2MHole01_cab04300

-- riskiest: one step of the tail propagation (the "leave-then-join" exclusion): a
-- full-arrival equality π (j+2) = M.lam * π (j+1) at level j+1 ≥ m₀+1 is impossible,
-- because against the detailed-balance upper bound it either fires `h j` (strict case)
-- or forces (M.lam - M.lamH) * π (j+1) = 0, hence π (j+1) = 0 since M.lamL > 0
theorem step (M : Model) (hM : M.Standing) (π : ℕ → ℝ) (hπ : π ∈ PiAP M)
    (h : ∀ m : ℕ, π (m + 1) < M.lam * π m → π (m + 2) = M.lamH * π (m + 1))
    (j : ℕ) (hj : π (j + 1) = M.lamH * π j) :
    π (j + 2) = M.lamH * π (j + 1) := by
  (first | exact P2MHole01_cab04300.solution M hM π hπ h j hj | (apply P2MHole01_cab04300.solution <;> assumption))

-- the trichotomy step: not strict against the detailed-balance upper bound means equality
theorem below_one (M : Model) (hM : M.Standing) (π : ℕ → ℝ) (hπ : π ∈ PiAP M)
    (k : ℕ) (hne : ¬ π (k + 1) < M.lam * π k) :
    π (k + 1) = M.lam * π k := by
  exact (lt_or_eq_of_le (hπ.2.2.1 k).2).resolve_left hne

theorem solution (M : Model) (hM : M.Standing) (π : ℕ → ℝ) (hπ : π ∈ PiAP M)
    (h : ∀ m : ℕ, π (m + 1) < M.lam * π m → π (m + 2) = M.lamH * π (m + 1)) :
    (∀ m : ℕ, π (m + 1) = M.lam * π m) ∨
      ∃ m : ℕ, (∀ k, k < m → π (k + 1) = M.lam * π k) ∧ π (m + 1) < M.lam * π m ∧
        ∀ k, m < k → π (k + 1) = M.lamH * π k := by
  by_cases hAll : ∀ m : ℕ, π (m + 1) = M.lam * π m
  · exact Or.inl hAll
  · push Not at hAll
    obtain ⟨m, hm⟩ : ∃ m : ℕ, π (m + 1) < M.lam * π m := by
      obtain ⟨m, hne⟩ := hAll
      exact ⟨m, (lt_or_eq_of_le (hπ.2.2.1 m).2).resolve_right hne⟩
    let S : Set ℕ := {m | π (m + 1) < M.lam * π m}
    have hS : S.Nonempty := Set.nonempty_of_mem hm
    let m₀ := sInf S
    have hm₀ : π (m₀ + 1) < M.lam * π m₀ := by
      change m₀ ∈ S
      exact Nat.sInf_mem hS
    have hbelow : ∀ k, k < m₀ → π (k + 1) = M.lam * π k := by
      intro k hk
      apply below_one M hM π hπ k
      intro hmk
      have hinf : m₀ ≤ k := Nat.sInf_le hmk
      linarith
    have hbase : π (m₀ + 2) = M.lamH * π (m₀ + 1) := h m₀ hm₀
    have htail : ∀ k, m₀ < k → π (k + 1) = M.lamH * π k := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.succ_le_of_lt hk)
      clear hk
      induction d with
      | zero => exact hbase
      | succ d ih => exact step M hM π hπ h (m₀.succ + d) ih
    exact Or.inr ⟨m₀, hbelow, hm₀, htail⟩
