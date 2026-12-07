-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.HolTPf.mem_dom_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:22.802267+00:00
-- url     : https://prove2.me/submissions/04e72ce0-e08f-44ed-8862-2b00c4555c59

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (Z : Fin n → Fin n → ℂ) : Z ∈ Dom n ↔ (imM (Matrix.of Z)).PosDef := by 
  exact Iff.rfl
