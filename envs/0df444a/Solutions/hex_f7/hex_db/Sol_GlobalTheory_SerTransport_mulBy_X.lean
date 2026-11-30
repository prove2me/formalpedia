-- Prove2me | solution 1 for GlobalTheory.SerTransport.mulBy_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:39.334448+00:00
-- url     : https://prove2.me/submissions/430c6824-8749-4c05-8900-bb67ddf8c438

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.SerTransport
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
variable (g : GL3Theta.G1 p)
namespace GlobalTheory.SerTransport
theorem _root_.solution (c : ℂ_[p]) : (g.mulBy c (GL3Theta.Xv ()) : MvPowerSeries Unit ℂ_[p]) =
    subst (C c * g.l : PowerSeries ℂ_[p]) g.ex := by
  have : g.lg (GL3Theta.Xv ()) = g.l := X_subst g.l
  rw [GL3Theta.G1.mulBy, this]
  rfl
end GlobalTheory.SerTransport
