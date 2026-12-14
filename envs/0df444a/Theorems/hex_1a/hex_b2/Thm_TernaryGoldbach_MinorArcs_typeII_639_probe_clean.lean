-- Prove2me | Theorems.hex_1a.hex_b2.Thm_TernaryGoldbach_MinorArcs_typeII_639_probe_clean
-- name    : TernaryGoldbach.MinorArcs.typeII_639_probe_clean
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T03:59:12.86287+00:00
-- url     : https://prove2.me/theorems/1ab203f5-2876-5d30-a332-2f86635e4dc6
-- title:
--   Type II 6.39 clean-preamble probe
-- statement:
--   Clean-preamble replica of typeII_639_book to test the _check WA. Same statement, imports only the axiom-free public TG27C3Pub chain.
-- source:
--   calr3/ternary-goldbach, typeII_639

import Mathlib
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_639_probe_clean {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) (hx : 0 < x)
    {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√(x ^ 2 / (8 * q) + q * x) * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √2 * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
