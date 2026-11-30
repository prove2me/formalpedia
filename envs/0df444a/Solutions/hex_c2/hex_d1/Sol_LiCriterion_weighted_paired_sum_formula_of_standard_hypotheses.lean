-- Prove2me | solution 1 for LiCriterion.weighted_paired_sum_formula_of_standard_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:14:18.90396+00:00
-- url     : https://prove2.me/submissions/036e0175-9bdc-422e-a528-8dcc3189d3d9

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_8f.hex_b1.Thm_LiCriterion_weighted_paired_sum_formula_of_mtest_and_cauchy
import Theorems.hex_5d.hex_51.Thm_LiCriterion_genus_one_of_weighted_genus
import Theorems.hex_c3.hex_db.Thm_LiCriterion_separation_radius_exists_of_summable_inv_norm_sq


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
            (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by
  exact
    weighted_paired_sum_formula_of_mtest_and_cauchy hgenus
      (separation_radius_exists_of_summable_inv_norm_sq (genus_one_of_weighted_genus hgenus)) hhad
end LiCriterion
