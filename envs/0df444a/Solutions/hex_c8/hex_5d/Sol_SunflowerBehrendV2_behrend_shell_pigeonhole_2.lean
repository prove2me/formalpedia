-- Prove2me | solution 2 for SunflowerBehrendV2.behrend_shell_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:20:48.278705+00:00
-- url     : https://prove2.me/submissions/ffd92c4e-bcd7-4843-a013-5fc0a0d046b7

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_63.hex_94.Thm_SunflowerBehrendV2_sumShellCounts_eq_length

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (shell : α → Nat) (S : List α) (K : Nat)
    (hbound : ∀ x ∈ S, shell x ≤ K) :
    ∃ R : Nat, R ≤ K ∧ S.length ≤ (K + 1) * shellCount shell S R := by
  have haux : ∀ M : Nat, ∃ R : Nat, R ≤ M ∧
      sumShellCounts shell S M ≤ (M + 1) * shellCount shell S R := by
    intro M
    induction M with
    | zero =>
        exact ⟨0, Nat.le_refl 0, by simp [sumShellCounts]⟩
    | succ m ihm =>
        rcases ihm with ⟨R₀, hR₀, hle0⟩
        by_cases hcmp : shellCount shell S R₀ ≤ shellCount shell S (m + 1)
        · refine ⟨m + 1, Nat.le_refl _, ?_⟩
          simp only [sumShellCounts]
          have hmul : (m + 1) * shellCount shell S R₀ ≤ (m + 1) * shellCount shell S (m + 1) :=
            Nat.mul_le_mul_left (m + 1) hcmp
          have hstep : (m + 1 + 1) * shellCount shell S (m + 1) =
              (m + 1) * shellCount shell S (m + 1) + shellCount shell S (m + 1) := Nat.succ_mul _ _
          omega
        · refine ⟨R₀, by omega, ?_⟩
          simp only [sumShellCounts]
          have hstep : (m + 1 + 1) * shellCount shell S R₀ =
              (m + 1) * shellCount shell S R₀ + shellCount shell S R₀ := Nat.succ_mul _ _
          omega
  rcases haux K with ⟨R, hRK, hle⟩
  rw [sumShellCounts_eq_length shell S K hbound] at hle
  exact ⟨R, hRK, hle⟩
