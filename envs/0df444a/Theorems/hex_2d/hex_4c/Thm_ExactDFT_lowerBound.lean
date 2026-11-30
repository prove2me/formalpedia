-- Prove2me | Theorems.hex_2d.hex_4c.Thm_ExactDFT_lowerBound
-- name    : ExactDFT.lowerBound
-- status  : Open
-- author  : @LG
-- created : 2026-11-30T00:24:54.095132+00:00
-- url     : https://prove2.me/theorems/2d4cf495-196a-456e-9aa1-71a8c16e5bfe
-- title:
--   Known lower bound for exact DFT circuits
-- statement:
--   There is an absolute constant $c>0$ such that every exact binary complex linear circuit computing the unnormalized positive-sign DFT of every length $n\ge2$ uses at least $c n\sqrt{\log_2 n}$ charged gates. Coefficients are unrestricted complex numbers; no conditioning or unitarity assumption is imposed.
-- source:
--   OpenAI, *The logarithmic exponent of finite Fourier transforms*, Theorem 1.1, 24 November 2026, https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf, Theorem 1.1, specialized to the cyclic group of order $n$ and the complex field.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem lowerBound :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ s : ℕ, ∀ p : Circuit ℂ (Fin n) (Fin n) s,
          p.matrix = dftMatrix n →
          c * (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (s : ℝ) := by
  sorry

end ExactDFT
