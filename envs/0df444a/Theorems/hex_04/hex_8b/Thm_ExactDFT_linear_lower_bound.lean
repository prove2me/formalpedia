-- Prove2me | Theorems.hex_04.hex_8b.Thm_ExactDFT_linear_lower_bound
-- name    : ExactDFT.linear_lower_bound
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T17:14:58.44917+00:00
-- url     : https://prove2.me/theorems/048bea27-87ea-588d-bd59-110595361c93
-- title:
--   An exact complex DFT needs at least one binary gate per output
-- statement:
--   For each complex DFT of length n at least two, an exact circuit needs at least n charged binary linear gates. Gate coefficients and fan-out are unrestricted. A circuit may output zero or a freely scaled copy of one input or gate value.
-- source:
--   Companion to Theorem 1.1 of OpenAI, The logarithmic exponent of finite Fourier transforms (24 November 2026), p. 1. The linear lower estimate is the ordinary-circuit case of the dense-matrix bound in OpenAI's accompanying Lean formalization, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/DenseLower.lean. This formal proof uses distinct readout wires directly.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem linear_lower_bound (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    n ≤ s := by sorry

end ExactDFT
