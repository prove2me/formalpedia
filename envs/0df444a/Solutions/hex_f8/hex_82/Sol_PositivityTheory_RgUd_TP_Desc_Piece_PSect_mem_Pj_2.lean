-- Prove2me | solution 2 for PositivityTheory.RgUd.TP.Desc.Piece.PSect.mem_Pj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:05.049989+00:00
-- url     : https://prove2.me/submissions/10302b62-e042-4d3c-b222-c03b40ea63aa

import Mathlib
import Definitions.hex_1f.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_FrobeniusSections_CompIterateFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PSect
open Module Polynomial IntermediateField
variable {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
theorem solution {j : ℕ} {y : E} : y ∈ Pj E p j ↔ ∃ x : E, x ^ p ^ j = y := by 
  exact Iff.rfl
