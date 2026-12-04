-- Prove2me | solution 1 for PositivityTheory.NCmp.thetaTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:05:25.752082+00:00
-- url     : https://prove2.me/submissions/5f5c41fb-1ae6-4ee2-baf5-55a86a21621c

import Definitions.hex_b8.hex_b6.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdDefs
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.NCmp
open GlobalTheory.CuspRep GlobalTheory.ThetaPull
namespace PositivityTheory.NCmp
theorem _root_.solution : ThetaTw := fun L _ _ _ a π =>
  ⟨thetaSub π, (pull L a).submoduleMap π.V, fun o φ => Subtype.ext (act_pull o φ.1).symm⟩
end PositivityTheory.NCmp
