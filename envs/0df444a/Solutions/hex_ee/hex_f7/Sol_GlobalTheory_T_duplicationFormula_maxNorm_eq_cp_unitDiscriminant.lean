-- Prove2me | solution 1 for GlobalTheory.T.duplicationFormula_maxNorm_eq_cp_unitDiscriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:06.792282+00:00
-- url     : https://prove2.me/submissions/79b88538-e6d2-4eb9-be81-6cfc185ee078

import Mathlib
import Definitions.hex_9b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminant
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminantStatement
import Theorems.hex_c5.hex_66.Thm_GlobalTheory_DupNorm_max_norm_eq_padicComplex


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]), ‖W.a₁‖ ≤ 1 → ‖W.a₂‖ ≤ 1 → ‖W.a₃‖ ≤ 1 → ‖W.a₄‖ ≤ 1 → ‖W.a₆‖ ≤ 1 → ‖W.Δ‖ = 1 → ∀ x : ℂ_[p], max ‖x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈‖ ‖4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆‖ = max 1 ‖x‖ ^ 4 := by
  first | exact @GlobalTheory.DupNorm.max_norm_eq_padicComplex | exact GlobalTheory.DupNorm.max_norm_eq_padicComplex | (intros; apply GlobalTheory.DupNorm.max_norm_eq_padicComplex <;> assumption)
end _root_.GlobalTheory.T
