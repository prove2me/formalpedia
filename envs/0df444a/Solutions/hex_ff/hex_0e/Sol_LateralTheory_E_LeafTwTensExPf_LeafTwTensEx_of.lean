-- Prove2me | solution 1 for LateralTheory.E.LeafTwTensExPf.LeafTwTensEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:07.681917+00:00
-- url     : https://prove2.me/submissions/ec1be188-d728-4d7f-a096-df69efbfb84a

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_9f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExPf
import Theorems.hex_4e.hex_99.Thm_LateralTheory_E_LeafTwTensExPf_tau_isTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExPf
namespace LateralTheory.E.LeafTwTensExPf
theorem _root_.solution : LateralTheory.E.LeafTwPairExistsPf.LeafTwTensEx := by
  intro q _ i j
  exact ⟨_, tau _ _, tau_isTensor _ _⟩
end LateralTheory.E.LeafTwTensExPf
