-- Prove2me | solution 1 for Loeffen2008.Full.negative_power_density_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:01:16.203973+00:00
-- url     : https://prove2.me/submissions/51714c56-1171-4002-95de-b691f6cc7332

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section
theorem solution
    (l α : ℝ) (hl : 0 < l) (hα : 0 < α) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x := by
  let p : ℝ := -1 - α
  have hp : ContDiffOn ℝ ⊤ (fun x : ℝ => x ^ p) (Ioi 0) := by
    apply ContDiffOn.rpow contDiffOn_id contDiffOn_const
    intro x hx
    exact ne_of_gt hx
  have hpow : ∀ n : ℕ, 0 ≤ (-1 : ℝ)^n * (descPochhammer ℝ n).eval p := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ, descPochhammer_succ_eval]
        have hf : 0 ≤ -(p - (n : ℝ)) := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          dsimp [p]
          linarith
        have hprod : 0 ≤ ((-1 : ℝ)^n * (descPochhammer ℝ n).eval p) *
            (-(p - (n : ℝ))) := mul_nonneg ih hf
        calc
          0 ≤ ((-1 : ℝ)^n * (descPochhammer ℝ n).eval p) *
              (-(p - (n : ℝ))) := hprod
          _ = (-1 : ℝ)^(n+1) *
              ((descPochhammer ℝ n).eval p * (p - (n : ℝ))) := by
                rw [pow_succ]
                ring
  constructor
  · have hp' := hp.mul (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ => l) (Ioi 0))
    simpa [p, mul_comm] using hp'
  · intro n x hx
    have hpfin : ContDiffWithinAt ℝ n (fun z : ℝ => z ^ p) (Ioi 0) x :=
      (hp x hx).of_le (by simp)
    have hpx : ContDiffAt ℝ n (fun z : ℝ => z ^ p) x :=
      hpfin.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hpx hx
    have hmul := iteratedDerivWithin_const_mul hx (uniqueDiffOn_Ioi (0 : ℝ)) l hpfin
    have hmul' :
        iteratedDerivWithin n (fun z : ℝ => l * z ^ p) (Ioi 0) x =
          l * iteratedDerivWithin n (fun z : ℝ => z ^ p) (Ioi 0) x := by
      simpa using hmul
    have hmul'' :
        iteratedDerivWithin n
            (fun z : ℝ => l * Real.rpow z (-1 - α)) (Ioi 0) x =
          l * iteratedDerivWithin n (fun z : ℝ => z ^ p) (Ioi 0) x := by
      simpa [p] using hmul'
    rw [hmul'', hwithin]
    change 0 ≤ (-1 : ℝ)^n *
      (l * iteratedDeriv n (fun z : ℝ => z ^ p) x)
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    have hpowx : 0 ≤ x ^ (p - n) := Real.rpow_nonneg (le_of_lt hx) _
    have hcoef := hpow n
    have hprod := mul_nonneg hcoef hpowx
    have hfinal := mul_nonneg hprod hl.le
    simpa [p, mul_assoc, mul_left_comm, mul_comm] using hfinal

