-- Prove2me | Theorems.hex_22.hex_5b.Thm_LiCriterion_taylorCoeff_eq_li_symmetrized
-- name    : LiCriterion.taylorCoeff_eq_li_symmetrized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:24.222487+00:00
-- url     : https://prove2.me/theorems/225ba0eb-e740-518f-b17d-fa1185230961
-- title:
--   Li Criterion: taylor Coeff eq li symmetrized
-- statement:
--   **Fidelity, symmetrized form.**  The `n`-th Taylor coefficient of `ξ` under the Cayley map is
--   the half-sum, over the nontrivial zeros counted with multiplicity, of Li's summand
--   `1 - (1 - 1/ρ)^{n+1}` and its mirror image under `ρ ↦ 1 - ρ`.
--
--   This is the criterion's `λ_{n+1}` in the arithmetic form of Li (1997) and Bombieri–Lagarias,
--   written symmetrically so that no invariance of the multiplicity under the pairing is needed.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L124-L133
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L124-L133

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.taylorCoeff_eq_li_symmetrized (n : ℕ) :
    taylorCoeff riemannXi n
      = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) *
            ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
              + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1))) := by sorry
