-- Prove2me | solution 1 for OnlineSelfishLB.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:42:00.179957+00:00
-- url     : https://prove2.me/submissions/afd76f1e-3b13-4dc9-8010-9bfaddcd4272

import Mathlib
import Theorems.hex_93.hex_14.Thm_OnlineSelfishLB_certMech_props
import Theorems.hex_b5.hex_d6.Thm_OnlineSelfishLB_certMech_polytime

open OnlineSelfishLB BlottoFPTAS.Main.BitRAM

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ (F : (m : ℕ) → Mechanism m) (Pa Pp : Program) (Ct K : ℕ),
      IsPolyTimeImpl F Pa Pp Ct K ∧
      ∀ m : ℕ, 0 < m →
        IsValid (F m).alg ∧ MachineTruthful (F m).alg (F m).pay ∧
          JobTruthful (F m).alg (F m).fee ∧
          ∀ (n : ℕ) (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
            expObj (F m).alg s p (fun ω => makespan (completion s p ω)) ≤
                C * (Real.logb 2 m + 1) * optMakespan s p ∧
              1 - 1 / (m : ℝ) ^ 2 ≤
                probEvent (F m).alg s p (fun ω => makespan (completion s p ω) ≤
                  C * (Real.logb 2 m + 1) * optMakespan s p) := by
  obtain ⟨C, hC, h⟩ := certMech_props
  obtain ⟨Pa, Pp, Ct, K, hP⟩ := certMech_polytime
  exact ⟨C, hC, certMech, Pa, Pp, Ct, K, hP, h⟩
