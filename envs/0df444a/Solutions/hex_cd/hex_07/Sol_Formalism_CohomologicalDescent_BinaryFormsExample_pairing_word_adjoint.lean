-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.pairing_word_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:58:54.585054+00:00
-- url     : https://prove2.me/submissions/76b0bf3c-8025-4561-9675-139fcdb7f501

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_73.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_list_adjoint
import Theorems.hex_1a.hex_e4.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_wordProducts_eq_list_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) {n : ℕ} (g : Fin n → R × P)
    (x y : V) : B (S.Fw g x) y = B x (S.Ew g y) := by
  rw [(wordProducts_eq_list_prod S g).1, (wordProducts_eq_list_prod S g).2]; exact pairing_list_adjoint S B h _ x y
end Formalism.CohomologicalDescent.BinaryFormsExample
