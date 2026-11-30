-- Prove2me | solution 1 for GlobalTheory.ThetaAlgebraic.Gen.contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:01:51.043529+00:00
-- url     : https://prove2.me/submissions/892e0d8d-bbda-4c99-8806-754c6db5c85a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrtStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDualStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_38.hex_74.Thm_GlobalTheory_JetConj_JetRel_const
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul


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
open GlobalTheory GlobalTheory.ThetaAlgebraic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type}
variable {v : ι → V}
namespace GlobalTheory.ThetaAlgebraic
namespace Gen
theorem _root_.solution {G : V → ℂ} (h : Gen v G) (n : WithTop ℕ∞) : ContDiff ℂ n G := by
  induction h with
  | const c _ => exact contDiff_const
  | lin g hg _ l _ => exact hg.contDiff.comp l.contDiff
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG
end Gen
end GlobalTheory.ThetaAlgebraic
