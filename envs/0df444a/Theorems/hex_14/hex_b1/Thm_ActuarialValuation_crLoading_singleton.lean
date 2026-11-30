-- Prove2me | Theorems.hex_14.hex_b1.Thm_ActuarialValuation_crLoading_singleton
-- name    : ActuarialValuation.crLoading_singleton
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:37:37.321548+00:00
-- url     : https://prove2.me/theorems/14b1c067-91f3-46d9-b963-d3e332a3773e
-- title:
--   Coherent worst-case actuarial premium and portfolio: crLoading_singleton
-- statement:
--   No distribution ambiguity means no robust loading beyond equivalence premium.
--
--   Mathematical relation:
--
--   $$
--   crLoading\_singleton
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 22, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://doi.org/10.1111/1467-9965.00068. The proposed model is rooted in Promislow chapter 22. The target Lean identity is an original derivation, not a verbatim published result. Published source page 412 gives the actuarial risk assessment chapter context; the Lean statement is an original derived target.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_8d.hex_a1.Def_actuarial_crLoading

namespace ActuarialValuation

theorem crLoading_singleton {n : ℕ} (p X : Fin n→ℝ) : crLoading p p X=0 := by sorry

end ActuarialValuation
