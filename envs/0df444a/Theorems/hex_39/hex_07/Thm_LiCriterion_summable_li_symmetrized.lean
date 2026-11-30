-- Prove2me | Theorems.hex_39.hex_07.Thm_LiCriterion_summable_li_symmetrized
-- name    : LiCriterion.summable_li_symmetrized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:05.728659+00:00
-- url     : https://prove2.me/theorems/3907de9c-2bea-4b9b-8f9c-ca729a852223
-- title:
--   Li Criterion: summable li symmetrized
-- statement:
--   **The symmetrized zero sum converges.**  The weighted paired family summed in
--   `taylorCoeff_eq_li_symmetrized` is summable, so the `∑'` there denotes the genuine symmetric
--   sum over the zeros and not Lean's default value for a non-summable family.  Unconditional: the
--   genus-1 weighted summability comes from `order ξ ≤ 1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L139-L147
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L139-L147

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.summable_li_symmetrized (n : ℕ) :
    Summable (fun ρ : NontrivialZero =>
      (analyticOrderNatAt riemannXi ρ.val : ℂ) *
        ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
          + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1)))) := by sorry
