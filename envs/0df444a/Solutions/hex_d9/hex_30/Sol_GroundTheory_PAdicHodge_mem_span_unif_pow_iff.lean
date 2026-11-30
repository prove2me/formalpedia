-- Prove2me | solution 1 for GroundTheory.PAdicHodge.mem_span_unif_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:42.780606+00:00
-- url     : https://prove2.me/submissions/aab49d56-2590-459b-8cf4-14e7ad9ad017

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (normInteger K)]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : normInteger K} (n : ℕ) :
    x ∈ span {ϖ ^ n} ↔ ‖(x : K)‖ ≤ ‖(ϖ : K)‖ ^ n := by
  rw [← span_singleton_pow, mem_span_singleton_pow_iff]
end GroundTheory.PAdicHodge
