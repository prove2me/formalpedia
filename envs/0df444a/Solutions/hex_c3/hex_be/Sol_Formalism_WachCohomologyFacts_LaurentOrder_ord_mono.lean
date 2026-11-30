-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:17:53.357307+00:00
-- url     : https://prove2.me/submissions/c4ba2201-7345-486d-8398-3d56f0de62c9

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
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution {i j : ℤ} {x : LaurentSeries k} (hx : Ord j x) (h : i ≤ j) : Ord i x :=
  fun t ht => hx t (lt_of_lt_of_le ht h)
end Formalism.WachCohomologyFacts.LaurentOrder
