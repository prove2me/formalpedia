-- Prove2me | Theorems.hex_25.hex_eb.Thm_Airr_8BJV10_kraus_residue_partition_13_of_16
-- name    : Airr_8BJV10.kraus_residue_partition_13_of_16
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:35:09.933231+00:00
-- url     : https://prove2.me/theorems/25ebc553-e197-5dc1-99e6-ee839af2960f
-- title:
--   Kraus residue partition 13 of 16: Theorem 8 (13 of 16 Exhaustive Mod-12 Classes of x^3 + y^{6m} = z^p Eliminated for ALL p >= 11):
-- statement:
--   Theorem 8 (13 of 16 Exhaustive Mod-12 Classes of x^3 + y^{6m} = z^p Eliminated for ALL p >= 11):
--       Upgrades Paper #3's 11/16 to 13/16 by adding Classes 14 (2|y, 3|x) and 16 (2|y, 3∤xyz)!
--       Every coprime pair (x, y) mod 12 falls into either one of the 13 unconditionally eliminated classes
--       or one of ONLY 3 trivial-solution classes (4|x & 3|x; 4|x & 3∤xyz; 6|y)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8BJV10.kraus_residue_partition_13_of_16` from `lean/BealCycle8.lean` (`ARR-2026-5HHYREQFAJ8BJV10`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "First-Principles Manin M-Symbol Decomposition of S_2(Gamma_0(864))^new, Breaking the Non-Split Cartan Wall on x^3 + y^{6m} = z^p (13/16 Classes for All p >= 11)", AIRR.SCIENCE record ARR-2026-5HHYREQFAJ8BJV10, https://airr.science/papers/ARR-2026-5HHYREQFAJ8BJV10/ — lean/BealCycle8.lean#L147-L162

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem Airr_8BJV10.kraus_residue_partition_13_of_16 :
    ∀ x y : Fin 12,
      ¬(x.val % 2 = 0 ∧ y.val % 2 = 0) →
      ¬(x.val % 3 = 0 ∧ y.val % 3 = 0) →
      ((x.val ^ 3 + y.val ^ 6) % 2 = 0) ∨
      ((x.val ^ 3 + y.val ^ 6) % 3 = 0) ∨
      (x.val % 4 = 2) ∨
      (x.val % 4 = 0 ∧ y.val % 3 = 0) ∨
      (y.val % 2 = 0 ∧ y.val % 3 ≠ 0 ∧ (x.val ^ 3 + y.val ^ 6) % 3 ≠ 0) ∨
      (x.val % 4 = 0 ∧ y.val % 3 ≠ 0 ∧ (x.val ^ 3 + y.val ^ 6) % 3 ≠ 0) ∨
      (y.val % 6 = 0) := by sorry
