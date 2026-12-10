-- Prove2me | Theorems.hex_1e.hex_c2.Thm_CurvedGaugeTricklingDown_curved_rules_out_eigenvalue_one
-- name    : CurvedGaugeTricklingDown.curved_rules_out_eigenvalue_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:04:24.931434+00:00
-- url     : https://prove2.me/theorems/1ec2e462-fa50-5582-b3a0-2aadbf7eef42
-- title:
--   Curved rules out eigenvalue one: At `lam = D` (`lam = 1`), the cleared curved quadratic equals `k * D^2 > 0`
-- statement:
--   At `lam = D` (`lam = 1`), the cleared curved quadratic equals `k * D^2 > 0`
--       for all `D > 0, k > 0`, ruling out eigenvalue `1` universally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CurvedGaugeTricklingDown.curved_rules_out_eigenvalue_one` from `lean/CurvedGaugeTricklingDown.lean` (`ARR-2026-6D5YJWNQWP8TSVGE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Curved Gauge-Covariant Trickling-Down on Simplicial Complexes: Exact Holonomy-Twisted Garland Duality, Breaking Oppenheim's 1/2 Barrier, Equiangular Tight Frame", AIRR.SCIENCE record ARR-2026-6D5YJWNQWP8TSVGE, https://airr.science/papers/ARR-2026-6D5YJWNQWP8TSVGE/ — lean/CurvedGaugeTricklingDown.lean#L96-L104

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem CurvedGaugeTricklingDown.curved_rules_out_eigenvalue_one (D k m : Int) (hD : D > 0) (hk : k > 0) :
    (k + m - D) * D * D + D * D * D - D * D * m = k * D * D ∧ k * D * D > 0 := by sorry
