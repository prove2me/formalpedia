-- Prove2me | Theorems.hex_18.hex_35.Thm_Hsu2026_secD_equality_case
-- name    : Hsu2026.secD_equality_case
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:38:49.516252+00:00
-- url     : https://prove2.me/theorems/1835d193-2c30-5193-a200-24bfd98597b0
-- title:
--   Section III-D: the equality-case example
-- statement:
--   For both rows [g(x), 1 - g(x)] with g(x) = (1 + x^2)/3, the distribution [x*, 1 - x*] with x* = (3 - sqrt 5)/2 is invariant, and every two rows have common mass at least 2/3.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Section III-D

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem secD_equality_case :
    (IsProbRow ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2] ∧
      chainMap secDEqChain ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2] =
        ![(3 - Real.sqrt 5) / 2, 1 - (3 - Real.sqrt 5) / 2]) ∧
    ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      2 / 3 ≤ overlap (secDEqChain μ i) (secDEqChain ν j) := by sorry

end Hsu2026
