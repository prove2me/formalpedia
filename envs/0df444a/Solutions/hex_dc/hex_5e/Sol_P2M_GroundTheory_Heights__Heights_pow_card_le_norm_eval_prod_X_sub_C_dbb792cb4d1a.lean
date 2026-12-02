-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_pow_card_le_norm_eval_prod_X_sub_C_dbb792cb4d1a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:33.960574+00:00
-- url     : https://prove2.me/submissions/cf3decf1-b5b2-4878-847f-c813f3c524a6

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_db.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolySublevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (z : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, c ≤ ‖z - r‖) →
      c ^ Multiset.card s ≤ ‖(s.map fun r => Polynomial.X - Polynomial.C r).prod.eval z‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons r s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul, Multiset.card_cons,
      pow_succ, mul_comm]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_le_mul (h r (Multiset.mem_cons_self r s))
      (ih fun r' hr' => h r' (Multiset.mem_cons_of_mem hr')) (pow_nonneg hc _) (norm_nonneg _)
end GroundTheory.Heights₂.Heights
