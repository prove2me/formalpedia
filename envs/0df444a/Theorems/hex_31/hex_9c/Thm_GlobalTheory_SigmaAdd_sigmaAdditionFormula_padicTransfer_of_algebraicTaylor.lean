-- Prove2me | Theorems.hex_31.hex_9c.Thm_GlobalTheory_SigmaAdd_sigmaAdditionFormula_padicTransfer_of_algebraicTaylor
-- name    : GlobalTheory.SigmaAdd.sigmaAdditionFormula_padicTransfer_of_algebraicTaylor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:57:20.307655+00:00
-- url     : https://prove2.me/theorems/319cf423-5823-564d-ab70-5069f6feecdc
-- title:
--   Sigma Add: sigma Addition Formula padic Transfer of algebraic Taylor
-- statement:
--   The Sigma Add construction uses the sigma Addition Formula padic Transfer of algebraic Taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarAdditionFormulaPadicModelParameter.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarAdditionFormulaPadicModelParameter.lean#L121-L138

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicData
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeColumnsModelParameterSeries
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MvPowerSeriesThreeEqZeroOfSubstLines
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarAdditionFormulaPadicModelParameter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.SigmaAdd
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.SigmaAdd.sigmaAdditionFormula_padicTransfer_of_algebraicTaylor (lam : Qbar →+* ℂ_[p]) {F G : ℂ → ℂ} (hF : AlgEnt F) (hG : AlgEnt G)
    (h : (gap (PowerSeries.mk (coef1 F)) (PowerSeries.mk (coef1 G))
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) ℂ) = 0) :
    (gap (GL3Theta.ser1 lam F) (GL3Theta.ser1 lam G)
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) ℂ_[p]) = 0 := by sorry
