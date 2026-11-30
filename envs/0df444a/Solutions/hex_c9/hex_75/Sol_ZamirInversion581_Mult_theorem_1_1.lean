-- Prove2me | solution 1 for ZamirInversion581.Mult.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:19:59.182079+00:00
-- url     : https://prove2.me/submissions/3d9eb48e-0b28-48ad-8eb1-6c3a7e2052f1

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_da.hex_db.Def_ZamirInversion581_Mult_Machine
import Definitions.hex_e5.hex_d1.Def_ZI581_FIN

set_option autoImplicit false

open ZamirInversion581.Mult

set_option maxRecDepth 100000 in
theorem solution :
    ∃ (c : ℝ) (a : ℕ), 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (ε κ : ℝ) (n : ℕ) (I : InversionOracle F) (T : ℕ → NNReal),
            0 < ε → 0 < κ → κ ≤ 1 / 2 → 3 ≤ n →
            (n : NNReal) ^ 2 ≤ T n → T n ≤ T (2 * n) → (2 * (n : NNReal)) ^ 2 ≤ T (2 * n) →
            ε ≤ inverterSuccess I n →
            ε ≤ inverterSuccess I (2 * n) →
            ∀ B C : Matrix (Fin n) (Fin n) F,
              let E : ℕ := ⌈1 / ε⌉₊
              let K : ℕ := ⌈1 / κ⌉₊
              ∃ N : ℕ,
                AllRunsHaltWithin n I P (multInput n [n, E, K] B C) N T
                  (c * ε⁻¹ * (T (2 * n) : ℝ) *
                    (Real.log (2 * (n : ℝ) * (E : ℝ) * (K : ℝ))) ^ a) ∧
                1 - κ ≤ outputProb n I P (multInput n [n, E, K] B C) N (B * C) :=
  ZamirInversion581.Mult.ZI.main_thm
