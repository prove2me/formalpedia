-- Prove2me | solution 1 for UpperTheory.liftIdempotentFactorization_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:56.447325+00:00
-- url     : https://prove2.me/submissions/dba86eea-bda0-4629-809a-f0845ee773bb

import Mathlib
import Definitions.hex_30.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_LIdemLiftPf
import Definitions.hex_36.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorLiftOfPowMulSubOnePow
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LiftIdempotentFactorizationHolds
import Theorems.hex_07.hex_3c.Thm_UpperTheory_exists_monic_factor_lift_of_pow_mul_sub_one_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory
theorem _root_.solution :
    LateralTheory.E.LIdemLiftPf.LFact := by
  intro A _ I _ g hg n m h
  exact UpperTheory.exists_monic_factor_lift_of_pow_mul_sub_one_pow A I g hg n m h
end UpperTheory
