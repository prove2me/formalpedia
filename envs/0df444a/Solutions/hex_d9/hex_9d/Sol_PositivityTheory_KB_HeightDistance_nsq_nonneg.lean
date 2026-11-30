-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.nsq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:54.176603+00:00
-- url     : https://prove2.me/submissions/35ee8532-cbe2-43fe-9263-3d11671e9b97

import Mathlib
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution {N : ℕ} (v : Fin N → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun i _ => by positivity
end PositivityTheory.KB.HeightDistance
