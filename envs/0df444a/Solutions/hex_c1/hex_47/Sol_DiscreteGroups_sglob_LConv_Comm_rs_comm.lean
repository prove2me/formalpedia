-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.rs_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:19:08.402344+00:00
-- url     : https://prove2.me/submissions/56c0d1b3-0475-4aac-a70b-8359111faf0a

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution (W : Submodule ℂ V) {ι : Type*} (a : ι → Module.End ℂ V)
    (ha : ∀ i j, a i * a j = a j * a i) (h : ∀ i, ∀ v ∈ W, a i v ∈ W) (i j : ι) :
    rs W (a i) (h i) * rs W (a j) (h j) = rs W (a j) (h j) * rs W (a i) (h i) := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  show a i (a j (v : V)) = a j (a i (v : V))
  exact LinearMap.congr_fun (ha i j) v
end DiscreteGroups.sglob.LConv.Comm
