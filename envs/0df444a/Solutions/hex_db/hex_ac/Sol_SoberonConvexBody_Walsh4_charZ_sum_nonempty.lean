-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.charZ_sum_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:55:16.549744+00:00
-- url     : https://prove2.me/submissions/ab085ec9-5339-4e7b-81bd-04afecc6344d

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution :
    ∀ I : Index, I.Nonempty → (∑ s : Pattern, charZ I s) = 0 := by
  decide
end SoberonConvexBody.Walsh4
