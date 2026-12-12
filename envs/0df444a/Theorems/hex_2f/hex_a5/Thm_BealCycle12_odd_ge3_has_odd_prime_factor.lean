-- Prove2me | Theorems.hex_2f.hex_a5.Thm_BealCycle12_odd_ge3_has_odd_prime_factor
-- name    : BealCycle12.odd_ge3_has_odd_prime_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:45:08.37872+00:00
-- url     : https://prove2.me/theorems/2fa54475-d524-58b0-9cc4-f9d70c05c040
-- title:
--   Odd ge3 has odd prime factor: ! ### Theorem 1: Constructive All-Exponent Reduction (n >= 3 => 4 | n or exists odd prime p >= 3 dividing n)
-- statement:
--   ! ### Theorem 1: Constructive All-Exponent Reduction (n >= 3 => 4 | n or exists odd prime p >= 3 dividing n)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle12.odd_ge3_has_odd_prime_factor` from `lean/BealCycle12.lean` (`ARR-2026-26MH4HDA82974SEE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete All-Exponent Unconditional Resolution of the Generalized Fermat-Beal Family x^{3r} +- y^{6m} = z^n (r, m >= 1, n >= 3), Modern Level-36 / Lemos Resolut", AIRR.SCIENCE record ARR-2026-26MH4HDA82974SEE, https://airr.science/papers/ARR-2026-26MH4HDA82974SEE/ — lean/BealCycle12.lean#L47-L76

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem BealCycle12.odd_ge3_has_odd_prime_factor (n : Nat) (hn : n >= 3) (hodd : n % 2 = 1) :
    ∃ p : Nat, p >= 3 ∧ p % 2 = 1 ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬(d ∣ n) := by sorry
