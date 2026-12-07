-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wpt_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:00.335733+00:00
-- url     : https://prove2.me/submissions/d0db2b4c-5fb4-4bf4-acde-9c0136b1612f

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem solution {d : ℕ} {X : Scheme.{0}} (v : WVec d X) : Wpt v ≫ Wincl d = Pj.pt v.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
