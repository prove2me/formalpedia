-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.WR.D.contIpB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:57.447707+00:00
-- url     : https://prove2.me/submissions/f54bdf7a-0fe2-4fed-875e-16f6d1155d51

import Mathlib
import Definitions.hex_7c.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DensDefs
import Definitions.hex_fd.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_CardAddB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.D
open PositivityTheory.Rg.Sw
theorem solution {n : ℕ} (y : E n) : Continuous fun β : E n => ip β y := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
