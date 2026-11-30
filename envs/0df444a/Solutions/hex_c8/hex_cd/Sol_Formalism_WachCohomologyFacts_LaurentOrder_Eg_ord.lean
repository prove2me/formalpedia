-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.Eg_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:22:43.781539+00:00
-- url     : https://prove2.me/submissions/6c1dd4c6-e80b-47d1-8005-95369b4a761a

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_98.hex_7e.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_sum
import Theorems.hex_ed.hex_49.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mul
import Theorems.hex_13.hex_ed.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___ord_fae439dfb76f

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
variable {ℓ : ℕ} (P : PsiData k ℓ)
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0)) {b : ℤ}
    {x : Fin n → LaurentSeries k} (hx : ∀ j, Ord b (x j)) (m : Fin n) :
    Ord (b + ℓ) (Eg P g x m) := by
  apply ord_sum
  intro j _
  have := ord_mul (γ_ord P (hx j)) (P.φ_ord 1 _ (hg j m))
  rwa [mul_one] at this
end Formalism.WachCohomologyFacts.LaurentOrder
