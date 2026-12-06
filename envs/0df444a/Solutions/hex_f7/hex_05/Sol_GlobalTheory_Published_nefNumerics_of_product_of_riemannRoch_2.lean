-- Prove2me | solution 2 for GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:58.921286+00:00
-- url     : https://prove2.me/submissions/d9c9f870-0987-4805-9a94-d63c21d7e617

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefNumericsOfRiemannRoch
import Theorems.hex_fd.hex_14.Thm_GlobalTheory_Published_NefRiemannRoch_nefBigIff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution
    (h₁ : NefProductNonneg) (h₂ : NefRiemannRoch) : NefNumerics :=
  ⟨h₁, h₂.nefBigIff, h₂⟩
end GlobalTheory.Published
