-- Prove2me | solution 1 for GlobalTheory.KFinAvg.incKH_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:27.78909+00:00
-- url     : https://prove2.me/submissions/3157def1-921d-4a03-99b6-c50fc2d3c56e

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg
namespace GlobalTheory.KFinAvg
theorem _root_.solution (k r : ℕ) (u : subKH k r) : incKH k r u ∈ GlobalTheory.ThA.KH k r := u.2
end GlobalTheory.KFinAvg
