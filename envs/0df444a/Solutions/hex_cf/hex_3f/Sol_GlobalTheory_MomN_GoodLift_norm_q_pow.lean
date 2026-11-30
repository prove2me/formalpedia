-- Prove2me | solution 1 for GlobalTheory.MomN.GoodLift.norm_q_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:16:14.638256+00:00
-- url     : https://prove2.me/submissions/a493d44c-7e02-4c1b-8f19-82f7a8248602

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
import Definitions.hex_1f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrimeStatement
import Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.GoodLift
open GlobalTheory.MomOne.LiftChange
variable {g : ℕ} {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomN.GoodLift
theorem _root_.solution (n : ℕ) : ‖(q : ℂ_[q]) ^ n‖ = (q : ℝ) ^ (-(n : ℤ)) := by
  have : (q : ℂ_[q]) = algebraMap ℚ_[q] ℂ_[q] (q : ℚ_[q]) := by simp
  rw [norm_pow, this, norm_algebraMap', Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
end GlobalTheory.MomN.GoodLift
