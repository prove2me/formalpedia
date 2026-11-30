-- Prove2me | solution 1 for GlobalTheory.Chamber.rtStep_wt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:08:55.374159+00:00
-- url     : https://prove2.me/submissions/a1699155-8a5c-4066-9468-6b2409040171

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonal
import Theorems.hex_e6.hex_56.Thm_GlobalTheory_Chamber_rtStep_vec_mem
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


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
theorem _root_.solution {P Q : Finset (SV k)} (e : Q ⊆ P) {w : SV k} (h : w ∈ P) : wt Q w ∈ aP P :=
  sub_mem (rtStep_vec_mem h) (vecSpan_mono e (Submodule.starProjection_apply_mem _ _))
end GlobalTheory.Chamber
