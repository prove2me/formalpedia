-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.Gam_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:52.977472+00:00
-- url     : https://prove2.me/submissions/67c45dc2-8aa6-4cba-9b9e-9b7a3971ea1d

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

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
theorem _root_.solution (x y : Fin n → LaurentSeries k) : Gam P g (x - y) = Gam P g x - Gam P g y := by
  funext m
  simp [Gam, map_sub, sub_mul, Finset.sum_sub_distrib]
end Formalism.WachCohomologyFacts.LaurentOrder
