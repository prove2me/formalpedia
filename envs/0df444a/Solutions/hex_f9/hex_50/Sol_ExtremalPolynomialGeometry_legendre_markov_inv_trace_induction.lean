-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_markov_inv_trace_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:36:40.917209+00:00
-- url     : https://prove2.me/submissions/4518ba26-e33c-4fb9-b801-0a5b703040e7

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    (∀ n : Nat, (invTraceStepA n).1 * (2 * n + 1) = n * (invTraceStepA n).2) ∧
    (∀ m : Nat, 3 * (invTraceStepB m).1 * (2 * m + 3) = m * (invTraceStepB m).2) ∧
    (∀ n : Nat, 2 ≤ n →
      let a := invTraceStepA n
      let b := invTraceStepB (n - 2)
      3 * (4 * n ^ 2 - 1) * (a.1 * b.2 + b.1 * a.2)
        = (2 * (4 * n ^ 2 - 3 * n - 1)) * (a.2 * b.2)) := by
  have hA : ∀ n : Nat, (invTraceStepA n).1 * (2 * n + 1) = n * (invTraceStepA n).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [invTraceStepA]
      have hid :
          ((invTraceStepA n).1 * ((2 * n + 1) * (2 * n + 3)) + (invTraceStepA n).2) * (2 * (n + 1) + 1)
            = ((invTraceStepA n).1 * (2 * n + 1)) * (2 * n + 3) ^ 2 + (invTraceStepA n).2 * (2 * n + 3) := by
        grind
      rw [hid, ih]
      grind
  have hB : ∀ m : Nat, 3 * (invTraceStepB m).1 * (2 * m + 3) = m * (invTraceStepB m).2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [invTraceStepB]
      have hid :
          3 * ((invTraceStepB m).1 * ((2 * m + 3) * (2 * m + 5)) + (invTraceStepB m).2) * (2 * (m + 1) + 3)
            = (3 * (invTraceStepB m).1 * (2 * m + 3)) * (2 * m + 5) ^ 2 + 3 * (invTraceStepB m).2 * (2 * m + 5) := by
        grind
      rw [hid, ih]
      grind
  refine ⟨hA, hB, ?_⟩
  intro n hn
  dsimp only
  have ha := hA n
  have hb := hB (n - 2)
  have h2m3 : 2 * (n - 2) + 3 = 2 * n - 1 := by omega
  rw [h2m3] at hb
  have h4n : 4 * n ^ 2 - 1 = (2 * n - 1) * (2 * n + 1) := by
    let m := n - 2
    have hm : n = m + 2 := by omega
    have hsum : (2 * n - 1) * (2 * n + 1) + 1 = 4 * n ^ 2 := by
      have h2n1 : 2 * n - 1 = 2 * m + 3 := by omega
      rw [h2n1, hm]; grind
    omega
  rw [h4n]
  have hstep1 :
      3 * ((2 * n - 1) * (2 * n + 1)) * ((invTraceStepA n).1 * (invTraceStepB (n - 2)).2
                                          + (invTraceStepB (n - 2)).1 * (invTraceStepA n).2)
        = 3 * (2 * n - 1) * ((invTraceStepA n).1 * (2 * n + 1)) * (invTraceStepB (n - 2)).2
          + (2 * n + 1) * (3 * (invTraceStepB (n - 2)).1 * (2 * n - 1)) * (invTraceStepA n).2 := by
    grind
  rw [hstep1, ha, hb]
  have hpoly : 3 * (2 * n - 1) * n + (2 * n + 1) * (n - 2) = 2 * (4 * n ^ 2 - 3 * n - 1) := by
    let m := n - 2
    have hm : n = m + 2 := by omega
    have h2n1 : 2 * n - 1 = 2 * m + 3 := by omega
    have hsub : 4 * n ^ 2 - 3 * n - 1 = 4 * m ^ 2 + 13 * m + 9 := by
      have hsum : (4 * m ^ 2 + 13 * m + 9) + 3 * n + 1 = 4 * n ^ 2 := by rw [hm]; grind
      omega
    rw [h2n1, hsub]
    have hnm : n - 2 = m := rfl
    rw [hnm, hm]; grind
  have hfac :
      3 * (2 * n - 1) * (n * (invTraceStepA n).2) * (invTraceStepB (n - 2)).2
        + (2 * n + 1) * ((n - 2) * (invTraceStepB (n - 2)).2) * (invTraceStepA n).2
        = (3 * (2 * n - 1) * n + (2 * n + 1) * (n - 2)) * ((invTraceStepA n).2 * (invTraceStepB (n - 2)).2) := by
    grind
  rw [hfac, hpoly]
