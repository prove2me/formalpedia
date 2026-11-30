-- Prove2me | solution 1 for LiCriterion.taylorCoeff_eq_weighted_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:33:25.196065+00:00
-- url     : https://prove2.me/submissions/ba4fa234-5866-4f2f-b3c8-0ce6d0be2130

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_c2.hex_d1.Thm_LiCriterion_weighted_paired_sum_formula_of_standard_hypotheses
import Theorems.hex_40.hex_5b.Thm_LiCriterion_xi_factorization_prod_with_multiplicity_of_hadamard_order_one
import Theorems.hex_00.hex_8e.Thm_LiCriterion_xi_hasFiniteOrder
import Theorems.hex_8d.hex_eb.Thm_LiCriterion_xi_order_le_one
import Theorems.hex_77.hex_f1.Thm_LiCriterion_xi_weighted_genus_one_of_hadamard_order_one


set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (n : ℕ) :
    taylorCoeff riemannXi n
      = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ :=
  weighted_paired_sum_formula_of_standard_hypotheses
    (xi_weighted_genus_one_of_hadamard_order_one xi_hasFiniteOrder xi_order_le_one)
    (xi_factorization_prod_with_multiplicity_of_hadamard_order_one xi_hasFiniteOrder
      xi_order_le_one) n
end LiCriterion
