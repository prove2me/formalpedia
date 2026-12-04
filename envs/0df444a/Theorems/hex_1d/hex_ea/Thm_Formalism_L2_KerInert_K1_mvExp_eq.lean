-- Prove2me | Theorems.hex_1d.hex_ea.Thm_Formalism_L2_KerInert_K1_mvExp_eq
-- name    : Formalism.L2.KerInert.K1.mvExp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:41:04.552049+00:00
-- url     : https://prove2.me/theorems/1dea09c3-3c5c-5fd9-a800-2585377c018d
-- title:
--   K1: mv Exp eq
-- statement:
--   The K1 construction uses the mv Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L161-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L161-L161

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_6d.hex_ba.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mvExp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
variable {l : ℕ} [Fact l.Prime]
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l

theorem Formalism.L2.KerInert.K1.mvExp_eq {σ : Type} (f : MvPowerSeries σ ℂ_[l]) : mvExp f = Formalism.HermitianLattices.ExpSeriesBivariate.expS f := by sorry
