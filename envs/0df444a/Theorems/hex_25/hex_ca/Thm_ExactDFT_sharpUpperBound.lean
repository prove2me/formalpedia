-- Prove2me | Theorems.hex_25.hex_ca.Thm_ExactDFT_sharpUpperBound
-- name    : ExactDFT.sharpUpperBound
-- status  : Open
-- author  : @LG
-- created : 2026-11-30T00:25:40.548993+00:00
-- url     : https://prove2.me/theorems/25ca85a4-6412-5d18-9e23-8505a2dec8af
-- title:
--   Epsilon-free exact DFT upper bound at the square-root-log scale
-- statement:
--   Prove that there is one constant $C>0$ such that for every integer length $n\ge2$, the exact unnormalized DFT has a binary complex linear circuit with at most $Cn\sqrt{1+\log_2 n}$ charged gates. Coefficients are unrestricted complex numbers; the circuit may depend on $n$; no coefficient-size, unitarity, or conditioning constraint is part of the statement.
-- source:
--   OpenAI, *The logarithmic exponent of finite Fourier transforms*, Theorem 1.1, 24 November 2026, https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; this is the epsilon-free endpoint explicitly left open after Theorem 1.1.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem sharpUpperBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
          p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) * Real.sqrt (1 + Real.logb 2 (n : ℝ)) := by
  sorry

end ExactDFT
