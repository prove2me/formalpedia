-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.HolTPf.dom_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:04:03.328682+00:00
-- url     : https://prove2.me/submissions/36a905d4-da55-4655-b431-ba6a7595cd5c

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem solution (W : Fin n → Fin n → ℂ) : W ∈ Dom n ↔ (ImM W).PosDef := by 
  exact Iff.rfl
