-- Prove2me | solution 1 for ElliottHalberstam.elliottHalberstamConjecture_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.231046+00:00
-- url     : https://prove2.me/submissions/cae18b87-ac1d-4ce0-8b64-b38645256181

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, θ < 1 → ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A :=
  Iff.rfl
