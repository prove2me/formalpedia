-- Prove2me | solution 1 for MindUpload.WindowNullspace.exactCommonRollingSumNullspace
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:00:52.788721+00:00
-- url     : https://prove2.me/submissions/20a3a732-3e9f-4378-a9d2-849965483f08

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace DotRolling
variable {G : Type*} [AddCommGroup G]

abbrev window (f : ℕ → G) (n i : ℕ) : G :=
  ∑ j ∈ Finset.range n, f (i+j)

abbrev vanishes (f : ℕ → G) (n : ℕ) : Prop :=
  ∀ i : ℕ, window f n i = 0

private theorem window_add (f : ℕ → G) (m n i : ℕ) :
    window f (m+n) i = window f m i + window f n (i+m) := by
  unfold window
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

private theorem window_step (f : ℕ → G) (n i : ℕ) :
    window f n i + f (i+n) = window f n (i+1) + f i := by
  have h₁ : window f (n+1) i = window f n i + f (i+n) :=
    Finset.sum_range_succ (fun j => f (i+j)) n
  have h₂ : window f (n+1) i = window f n (i+1) + f i := by
    unfold window
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    omega
  exact h₁.symm.trans h₂

private theorem vanishes_mul (f : ℕ → G) {n : ℕ} (h : vanishes f n) (k : ℕ) :
    vanishes f (n*k) := by
  induction k with
  | zero => intro i; simp [window]
  | succ k hk =>
    intro i
    rw [Nat.mul_succ, window_add, hk, h, zero_add]

private theorem vanishes_mod (f : ℕ → G) {m n : ℕ}
    (hm : vanishes f m) (hn : vanishes f n) : vanishes f (n % m) := by
  intro i
  have htotal := hn i
  rw [← Nat.mod_add_div n m, window_add, vanishes_mul f hm, add_zero] at htotal
  exact htotal

private theorem vanishes_gcd (f : ℕ → G) (m n : ℕ)
    (hm : vanishes f m) (hn : vanishes f n) : vanishes f (m.gcd n) := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hzero : m = 0
    · simpa [hzero] using hn
    · rw [Nat.gcd_rec]
      exact ih (n % m) (Nat.mod_lt _ (Nat.pos_of_ne_zero hzero)) m (vanishes_mod f hm hn) hm

theorem theoremCore (f : ℕ → G) (m n : ℕ) :
    (vanishes f m ∧ vanishes f n) ↔
      (∀ i : ℕ, f (i + m.gcd n) = f i) ∧ window f (m.gcd n) 0 = 0 := by
  constructor
  · rintro ⟨hm, hn⟩
    have h := vanishes_gcd f m n hm hn
    refine ⟨?_, h 0⟩
    intro i
    simpa only [h i, h (i+1), zero_add] using window_step f (m.gcd n) i
  · rintro ⟨hp, hz⟩
    have hv : vanishes f (m.gcd n) := by
      intro i
      induction i with
      | zero => exact hz
      | succ i hi =>
        have h := window_step f (m.gcd n) i
        rw [hp i] at h
        exact (add_right_cancel h).symm.trans hi
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_left m n
    obtain ⟨v, hv'⟩ := Nat.gcd_dvd_right m n
    exact ⟨hu.symm ▸ vanishes_mul f hv u, hv'.symm ▸ vanishes_mul f hv v⟩
end DotRolling

theorem solution {G : Type*} [AddCommGroup G] (f : ℕ → G) (m n : ℕ) :
    (DotRolling.vanishes f m ∧ DotRolling.vanishes f n) ↔
      (∀ i : ℕ, f (i + m.gcd n) = f i) ∧ DotRolling.window f (m.gcd n) 0 = 0 :=
  DotRolling.theoremCore f m n
