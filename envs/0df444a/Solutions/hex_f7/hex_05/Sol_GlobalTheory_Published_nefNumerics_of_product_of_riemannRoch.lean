-- Prove2me | solution 1 for GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:09:59.376468+00:00
-- url     : https://prove2.me/submissions/30ba05dc-703d-4ec5-b70d-7415ff154995

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefNumericsOfRiemannRoch
import Theorems.hex_fd.hex_14.Thm_GlobalTheory_Published_NefRiemannRoch_nefBigIff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
theorem solution
    (h₁ : NefProductNonneg) (h₂ : NefRiemannRoch) : NefNumerics := by
  exact ⟨h₁, h₂.nefBigIff, h₂⟩
