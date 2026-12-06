-- Prove2me | solution 1 for period_ring_base.BaseC.cancel_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:08.833813+00:00
-- url     : https://prove2.me/submissions/0ecbc957-d119-4d38-b0ca-5e6a102e229d

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution {N : ℕ} {y z : B l} (h : (l : B l) ^ N * y = (l : B l) ^ N * z) : y = z := by
  rw [← pow_u y N, ← pow_u z N, mul_comm y, mul_comm z, h]
end period_ring_base.BaseC
