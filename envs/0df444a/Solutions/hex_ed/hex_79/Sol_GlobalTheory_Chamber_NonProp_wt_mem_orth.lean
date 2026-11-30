-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.wt_mem_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:04:33.255057+00:00
-- url     : https://prove2.me/submissions/0e437d85-a43c-4c1a-a11a-c4424643d57f

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent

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
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}
namespace GlobalTheory.Chamber.NonProp
theorem _root_.solution (T : Finset (SV k)) (u : SV k) : wt T u ∈ (aP T)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _
end GlobalTheory.Chamber.NonProp
