-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.continuous_mR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:34.607493+00:00
-- url     : https://prove2.me/submissions/845a8a55-c8bb-4c3b-abeb-1b9ef1c9a43d

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.BasisPf
theorem _root_.solution : Continuous (fun g : GR n => mR g) := by
  unfold mR; fun_prop
end PositivityTheory.Rg.Sw.AbsSt.BasisPf
