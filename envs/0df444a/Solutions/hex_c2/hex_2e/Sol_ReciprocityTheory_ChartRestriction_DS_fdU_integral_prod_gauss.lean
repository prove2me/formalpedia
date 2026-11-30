-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdU_integral_prod_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:17:42.787814+00:00
-- url     : https://prove2.me/submissions/3bb87642-60d0-43c7-8704-453dc01e63ee

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
import Theorems.hex_ab.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_gauss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (b : PCoord ε → ℝ) (hb : ∀ ab, 0 < b ab) :
    ∫ y : PCoord ε → ℂ, ∏ ab : PCoord ε, Real.exp (-b ab * ‖y ab‖ ^ 2) = ∏ ab : PCoord ε, Real.pi / b ab := by
  exact (integral_fintype_prod_eq_prod
    (fun (ab : PCoord ε) (x : ℂ) => Real.exp (-b ab * ‖x‖ ^ 2))).trans
    (Finset.prod_congr rfl fun ab _ => fdU_integral_gauss (hb ab))
end ReciprocityTheory.ChartRestriction.DS
