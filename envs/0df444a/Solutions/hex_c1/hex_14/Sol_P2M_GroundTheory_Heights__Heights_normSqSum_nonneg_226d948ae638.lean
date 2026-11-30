-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_normSqSum_nonneg_226d948ae638
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:34:51.083232+00:00
-- url     : https://prove2.me/submissions/0c1fb212-c38a-49a0-b883-836d462b5825

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (z : Fin N → ℂ) : 0 ≤ normSqSum z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
end GroundTheory.Heights₂.Heights
