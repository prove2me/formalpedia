-- Prove2me | Theorems.hex_1a.hex_16.Thm_GlobalTheory_CMNormPhi_intSer_sq_of_eq
-- name    : GlobalTheory.CMNormPhi.intSer_sq_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:24.567136+00:00
-- url     : https://prove2.me/theorems/1a16ca05-313b-5945-bcce-590b7e8d76d8
-- title:
--   CMNorm Phi: int Ser sq of eq
-- statement:
--   The CMNorm Phi construction uses the int Ser sq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhAtMulByNorm.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhAtMulByNorm.lean#L37-L60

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

theorem GlobalTheory.CMNormPhi.intSer_sq_of_eq (h F f L : PowerSeries ℂ_[p]) (τ : ℂ_[p]) (n : ℕ) (hh : IntSer h)
    (hh0 : constantCoeff h = 0) (hh1 : coeff 1 h = τ) (hτ : ‖τ‖ = 1) (hF : constantCoeff F = 1)
    (hL : IntSer L) (hL0 : constantCoeff L = 1)
    (e : h ^ 2 * F ^ 2 = C (τ ^ 2) * X ^ 2 * (f ^ n) ^ 2 * L) : IntSer ((F⁻¹ * f ^ n) ^ 2) := by sorry
