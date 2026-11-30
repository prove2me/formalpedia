-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:25:00.750047+00:00
-- url     : https://prove2.me/submissions/83049c51-b98b-4ff6-8ee0-50119cd858ec

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero
import Theorems.hex_78.hex_17.Thm_Formalism_WachCohomologyFacts_LaurentOrder_le_order_of_ord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution {i j : ℤ} {x y : LaurentSeries k} (hx : Ord i x) (hy : Ord j y) : Ord (i + j) (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using ord_zero (i + j)
  by_cases hy0 : y = 0
  · subst hy0; simpa using ord_zero (i + j)
  intro t ht
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul_of_ne_zero (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx0)
    (HahnSeries.leadingCoeff_ne_zero.mpr hy0))]
  have := le_order_of_ord hx0 hx
  have := le_order_of_ord hy0 hy
  omega
end Formalism.WachCohomologyFacts.LaurentOrder
