-- Prove2me | solution 1 for Loeffen2008.Full.nonpositive_power_density_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:12:59.115595+00:00
-- url     : https://prove2.me/submissions/b5a2e3bc-5626-49ff-be86-1920abd5cc53

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem solution (l p : ℝ) (hl : 0 < l) (hp0 : p ≤ 0) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x p) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x p) (Ioi 0) x := by
  have hp : ContDiffOn ℝ ⊤ (fun x : ℝ => x ^ p) (Ioi 0) := by
    apply ContDiffOn.rpow contDiffOn_id contDiffOn_const
    intro x hx
    exact ne_of_gt hx
  have hcoef : ∀ n : ℕ,
      0 ≤ (-1 : ℝ)^n * (descPochhammer ℝ n).eval p := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ, descPochhammer_succ_eval]
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hf : 0 ≤ -(p - (n : ℝ)) := by
          linarith
        have hprod : 0 ≤
            ((-1 : ℝ)^n * (descPochhammer ℝ n).eval p) *
              (-(p - (n : ℝ))) := mul_nonneg ih hf
        calc
          0 ≤ ((-1 : ℝ)^n * (descPochhammer ℝ n).eval p) *
              (-(p - (n : ℝ))) := hprod
          _ = (-1 : ℝ)^(n+1) *
              ((descPochhammer ℝ n).eval p * (p - (n : ℝ))) := by
                rw [pow_succ]
                ring
  constructor
  · have hp' := hp.mul
      (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ => l) (Ioi 0))
    simpa [mul_comm] using hp'
  · intro n x hx
    have hpfin : ContDiffWithinAt ℝ n
        (fun z : ℝ => z ^ p) (Ioi 0) x :=
      (hp x hx).of_le (by simp)
    have hpx : ContDiffAt ℝ n (fun z : ℝ => z ^ p) x :=
      hpfin.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hpx hx
    have hmul := iteratedDerivWithin_const_mul hx
      (uniqueDiffOn_Ioi (0 : ℝ)) l hpfin
    have hmul' :
        iteratedDerivWithin n (fun z : ℝ => l * z ^ p) (Ioi 0) x =
          l * iteratedDerivWithin n (fun z : ℝ => z ^ p) (Ioi 0) x := by
      simpa using hmul
    have hmul'' :
        iteratedDerivWithin n
            (fun z : ℝ => l * Real.rpow z p) (Ioi 0) x =
          l * iteratedDerivWithin n (fun z : ℝ => z ^ p) (Ioi 0) x := by
      simpa using hmul'
    rw [hmul'', hwithin]
    change 0 ≤ (-1 : ℝ)^n *
      (l * iteratedDeriv n (fun z : ℝ => z ^ p) x)
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    have hpowx : 0 ≤ x ^ (p - n) :=
      Real.rpow_nonneg (le_of_lt hx) _
    have hsign := hcoef n
    have hprod := mul_nonneg hsign hpowx
    have hfinal := mul_nonneg hprod hl.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal
