-- Prove2me | Theorems.hex_42.hex_41.Thm_GlobalTheory_ThetaTransl_atU_mul_pow
-- name    : GlobalTheory.ThetaTransl.atU_mul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:42.282979+00:00
-- url     : https://prove2.me/theorems/4241dc9c-8238-595c-91b7-169685cd3c24
-- title:
--   Theta Transl: at U mul pow
-- statement:
--   The Theta Transl construction uses the at U mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslatePowerSeriesPowBoundedCoeffsOfTorsi.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslatePowerSeriesPowBoundedCoeffsOfTorsi.lean#L80-L97

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_5a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqThD
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSigmaStarTranslatePowDecompositionStatement
import Definitions.hex_fd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeDerivWeierstrassPParameterSeriesBouStatement
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorCombinationParameterSeriesAlgebraStatement
import Definitions.hex_5c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslatePowerSeriesPowBoundedCoeffsOfTorsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransl
open GlobalTheory.EvenTheta
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaTransl.atU_mul_pow {g : GL3Theta.G1 p} {F G : ℂ → ℂ} (hF : AlgEnt F) (hG : AlgEnt G) (m n : ℕ) :
    AlgEnt (fun z => F z ^ m * G z ^ n) ∧ g.atU (fun z => F z ^ m * G z ^ n) = g.atU F ^ m * g.atU G ^ n := by sorry
