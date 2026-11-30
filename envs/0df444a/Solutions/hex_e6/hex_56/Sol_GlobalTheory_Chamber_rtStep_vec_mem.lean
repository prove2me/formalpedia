-- Prove2me | solution 1 for GlobalTheory.Chamber.rtStep_vec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:59:37.762918+00:00
-- url     : https://prove2.me/submissions/39fb32d3-feb7-4d36-8a2d-22eb559e7d33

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
theorem _root_.solution {P : Finset (SV k)} {w : SV k} (h : w ∈ P) : vec w ∈ aP P :=
  Submodule.subset_span ⟨w, h, rfl⟩
end GlobalTheory.Chamber
