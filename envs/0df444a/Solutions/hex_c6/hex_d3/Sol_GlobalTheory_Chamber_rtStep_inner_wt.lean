-- Prove2me | solution 1 for GlobalTheory.Chamber.rtStep_inner_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:09:59.652283+00:00
-- url     : https://prove2.me/submissions/6eeac93c-fc91-4a83-b58c-62ec90b8e1cf

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.Chamber
theorem _root_.solution {Q : Finset (SV k)} (w : SV k) {a : A0 k} (ha : a ∈ aP Q) : ⟪wt Q w, a⟫_ℝ = 0 :=
  Submodule.inner_left_of_mem_orthogonal ha (Submodule.sub_starProjection_mem_orthogonal _)
end GlobalTheory.Chamber
