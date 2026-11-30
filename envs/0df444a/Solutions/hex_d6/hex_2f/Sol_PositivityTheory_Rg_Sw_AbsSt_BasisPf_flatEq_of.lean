-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.flatEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:48:22.393315+00:00
-- url     : https://prove2.me/submissions/61626bd7-499e-4fd2-b581-f6c7cae0f166

import Mathlib
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Definitions.hex_85.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FirstCountableBlockMatrices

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
namespace PositivityTheory.Rg.Sw.AbsSt.BasisPf
theorem _root_.solution (hI : Iwa) : FlatEq := by
  intro m n ε c t p q e sL ρ hL Q Q' hQ y
  obtain ⟨pp, k, hp, hk, rfl⟩ := hI n y
  rw [hL.law Q pp k hp, hL.law Q' pp k hp, hQ k hk]
end PositivityTheory.Rg.Sw.AbsSt.BasisPf
