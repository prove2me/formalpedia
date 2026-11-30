-- Prove2me | solution 1 for GlobalTheory.HWL.BanachEval.Bdd.continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:49.3258+00:00
-- url     : https://prove2.me/submissions/881205e2-95ae-4821-9c36-c3624238b142

import Mathlib
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachEval
open PowerSeries Filter Finset GlobalTheory.HWL.Disc
variable {K : Type} [NormedField K] {N : Type} [NormedCommRing N]
variable {c : K →+* N} {ν : N}
namespace GlobalTheory.HWL.BanachEval
namespace Bdd
theorem _root_.solution (hc : Bdd c) : Continuous c := by
  obtain ⟨C, h⟩ := hc
  exact AddMonoidHomClass.continuous_of_bound c C h
end Bdd
end GlobalTheory.HWL.BanachEval
