-- Prove2me | solution 1 for PI.ASDivW.lift_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:56.871174+00:00
-- url     : https://prove2.me/submissions/5aa794ba-c1d7-4eb7-ab97-7923c03c404d

import Mathlib
import Definitions.hex_aa.hex_a1.Def_Formalism_PeriodIntegrals_ArtSch
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_df.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TiltedDivisibility_TiltDivOfGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ASDivW
open scoped NNReal
open Ideal
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]
namespace PI.ASDivW
theorem _root_.solution (u : PreTilt O p) (m : ℕ) : lift u (m + 1) ^ p = lift u m := by
  rw [lift, lift, ← map_pow, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]
end PI.ASDivW
