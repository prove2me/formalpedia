-- Prove2me | solution 1 for BesselTuranWronskianV3.fa_regrouping_and_triple_zero_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:16:53.360671+00:00
-- url     : https://prove2.me/submissions/8fa0f570-b0eb-48f9-96f5-741c95f6139f

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (N : Nat) (hN : 1 ≤ N)
    (R s : Nat -> Int) :
    (sum1N N (fun k => coeffA R k * s k) =
      sum1N (N - 1) (fun m => R (m - 1) * R m * (((m + 1 : Nat) : Int) * s m + (m : Int) * s (m + 1))) +
      ((N + 1 : Nat) : Int) * R (N - 1) * R N * s N) ∧
    (sum1N N (fun k => altSign k * (k : Int) * coeffA R k) =
      altSign N * (N : Int) * ((N + 1 : Nat) : Int) * R (N - 1) * R N) ∧
    (sum1N N (fun k => altSign k * ((k : Int) * (k : Int) * (k : Int)) * coeffA R k) =
      sum1N (N - 1) (fun m =>
        altSign (m + 1) * (2 * (m : Int) + 1) * (m : Int) * ((m + 1 : Nat) : Int) * R (m - 1) * R m) +
      altSign N * ((N : Int) * (N : Int) * (N : Int)) * ((N + 1 : Nat) : Int) * R (N - 1) * R N) := by
  have halt_succ : ∀ k, altSign (k + 1) = - altSign k := by
    intro k; unfold altSign
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : k % 2 = 1 := by omega
      have h1 : (k + 1) % 2 = 0 := by omega
      simp [h0, h1]
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [sum1N, coeffA, altSign]
      grind
    | succ k' =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hA : coeffA R (k' + 2) =
          ((k' + 1 : Nat) : Int) * R k' * R (k' + 1) + ((k' + 3 : Nat) : Int) * R (k' + 1) * R (k' + 2) := by
        unfold coeffA
        have h0 : (k' + 2 == 0) = false := beq_false_of_ne (by omega)
        have h1 : (k' + 2 == 1) = false := beq_false_of_ne (by omega)
        simp only [h0, h1, Bool.false_eq_true, ite_false]
        have hs1 : k' + 2 - 1 = k' + 1 := by omega
        have hs2 : k' + 2 - 2 = k' := by omega
        have hs3 : k' + 2 + 1 = k' + 3 := by omega
        rw [hs1, hs2, hs3]
      refine ⟨?_, ?_, ?_⟩
      · rw [sum1N, ih1, hA]
        have hsub : k' + 2 - 1 = k' + 1 := by omega
        have hsub0 : k' + 1 - 1 = k' := by omega
        rw [hsub, hsub0, sum1N]
        clear halt_succ ih ih1 ih2 ih3 hA
        grind
      · rw [sum1N, ih2, hA]
        have hsgn : altSign (k' + 1 + 1) = - altSign (k' + 1) := halt_succ (k' + 1)
        have hsub : k' + 2 - 1 = k' + 1 := by omega
        have hsub0 : k' + 1 - 1 = k' := by omega
        rw [hsub, hsub0, hsgn]
        clear halt_succ ih ih1 ih2 ih3 hA
        grind
      · rw [sum1N, ih3, hA]
        have hsgn : altSign (k' + 1 + 1) = - altSign (k' + 1) := halt_succ (k' + 1)
        have hsub : k' + 2 - 1 = k' + 1 := by omega
        have hsub0 : k' + 1 - 1 = k' := by omega
        rw [hsub, hsub0, sum1N, hsgn]
        clear halt_succ ih ih1 ih2 ih3 hA
        grind
