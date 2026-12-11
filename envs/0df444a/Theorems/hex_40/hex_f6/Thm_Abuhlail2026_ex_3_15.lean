-- Prove2me | Theorems.hex_40.hex_f6.Thm_Abuhlail2026_ex_3_15
-- name    : Abuhlail2026.ex_3_15
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:00:50.851148+00:00
-- url     : https://prove2.me/theorems/40f64d32-906a-5452-a6c2-25d13ae57725
-- title:
--   Example 3.15: $B(3,2)$
-- statement:
--   In $B(3,2)$ the ideals are $\{0\},\{0,2\}$ and the whole semiring; the subtractive ones are $\{0\}$ and the whole; $\{0\}$ is k-maximal but not maximal, and $\{0,2\}$ is the unique maximal ideal.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Example 3.15

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem ex_3_15 :
    B32.IsCommutative ∧ B32.IsUnital ∧
      (∀ I, B32.IsIdeal I ↔ I = {0} ∨ I = {0, 2} ∨ I = Set.univ) ∧
      (∀ I, B32.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧
      B32.IsKMaximal {0} ∧ ¬ B32.IsMaximal {0} ∧ (∀ m, B32.IsMaximal m ↔ m = {0, 2}) := by sorry

end Abuhlail2026
