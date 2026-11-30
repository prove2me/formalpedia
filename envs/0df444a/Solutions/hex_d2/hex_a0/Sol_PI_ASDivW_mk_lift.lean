-- Prove2me | solution 1 for PI.ASDivW.mk_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:57:38.934814+00:00
-- url     : https://prove2.me/submissions/cfc71068-9f13-43cc-bd0d-7da5b3ba63d9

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
theorem _root_.solution (u : PreTilt O p) (m : ℕ) :
    Ideal.Quotient.mk (span {(p : O)}) (lift u m) = PreTilt.coeff m u := by
  rw [lift, PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]
end PI.ASDivW
