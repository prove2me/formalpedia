-- Prove2me | solution 1 for GlobalTheory.MatLog.norm_logS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:01:27.458523+00:00
-- url     : https://prove2.me/submissions/af228f2e-73c5-4e2c-ab81-a0338cf23185

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_MatLog_norm_term_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatLog
open NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
namespace GlobalTheory.MatLog
theorem _root_.solution {y : A} (hy : ‖y‖ < 1) : ‖logS y‖ ≤ ‖y‖ * (1 - ‖y‖)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg y) hy).mul_left ‖y‖) (norm_term_le y)
end GlobalTheory.MatLog
