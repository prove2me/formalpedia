-- Prove2me | Theorems.hex_42.hex_26.Thm_P2M_GlobalTheory_CMNormPhi_atU_prod__3598ad91024b
-- name    : P2M_GlobalTheory_CMNormPhi_atU_prod__3598ad91024b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:49:14.260644+00:00
-- url     : https://prove2.me/theorems/42262164-c01c-5b82-aade-4f6c480c4c93
-- title:
--   P2 M Global Theory CMNorm Phi at U prod  3598ad91024b: P2 M Global Theory CMNorm Phi at U prod  3598ad91024b
-- statement:
--   The P2 M Global Theory CMNorm Phi at U prod  3598ad91024b construction uses the P2 M Global Theory CMNorm Phi at U prod  3598ad91024b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhAtMulByNorm.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhAtMulByNorm.lean#L62-L74

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_8c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicModelAbscissaLeOneOfTorsionCoprimeStatement
import Definitions.hex_a3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarMulSqEqProdKernelQuotientsStatement
import Definitions.hex_08.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralOfSqIntegralOddStatement
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvPhiSeriesSubNsmulEqDivStatement
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_a7.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_NormLeOneOfIntegralInt
import Definitions.hex_a2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhAtMulByNorm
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
noncomputable section
open GlobalTheory GlobalTheory.CMNormPhi
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_CMNormPhi_atU_prod__3598ad91024b (g : GL3Theta.G1 p) {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ} (hF : ∀ i, AlgEnt (F i)) :
    AlgEnt (fun z => ∏ i ∈ s, F i z) ∧ g.atU (fun z => ∏ i ∈ s, F i z) = ∏ i ∈ s, g.atU (F i) := by sorry

alias «GlobalTheory».«CMNormPhi».«atU_prod'» := P2M_GlobalTheory_CMNormPhi_atU_prod__3598ad91024b
