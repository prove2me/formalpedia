-- Prove2me | Theorems.hex_22.hex_80.Thm_FD1D_finite_average_expected_cost_le_six
-- name    : FD1D.finite_average_expected_cost_le_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:50.690846+00:00
-- url     : https://prove2.me/theorems/22807ba4-ab95-54e8-8e77-ed86096bb2b3
-- title:
--   FD1 D: finite average expected cost le six
-- statement:
--   For `T ≥ m²`, an averaged equation-(3)/Jensen estimate along the concrete
--   iterates from the refreshed law implies average expected cost at most `6a/m`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L110-L206
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L110-L206

import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.finite_average_expected_cost_le_six
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T)
    (cost : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m → ℝ)
    (htransport :
      (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect (cost t)) / (T : ℝ) ≤
        1 / (leafCount m : ℝ) +
          (parameterA m : ℝ) / Real.sqrt 6 *
            Real.sqrt
              ((∑ t ∈ Finset.range T,
                  (refreshedIterate m hm t).expect
                    (parameterizedHazardEnergy m)) / (T : ℝ) -
                1 / (m : ℝ) ^ 2)) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect (cost t)) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by sorry
