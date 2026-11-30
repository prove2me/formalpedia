-- Prove2me | Theorems.hex_05.hex_d5.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_nat
-- name    : Formalism.L2.Th1.D.SubstitutionCoefficientLemmas.inS_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:09:27.504303+00:00
-- url     : https://prove2.me/theorems/05d5f68a-7b1f-42d7-8d61-eb4dbe9f2788
-- title:
--   Substitution Coefficient Lemmas: in S nat
-- statement:
--   The Substitution Coefficient Lemmas construction uses the in S nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/IntegralPartAtVariable.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/IntegralPartAtVariable.lean#L137-L145

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp frobVar)
open MvPowerSeries
open Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
open Pair InverseCommuting
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {l : ℕ} {σ : K →+* K} {F be0 : MvPowerSeries (Fin 2) K}

theorem Formalism.L2.Th1.D.SubstitutionCoefficientLemmas.inS_nat (hU : UnrOK K l σ) (hF : IsLawOfLog l F) (hB : BetaHyp l F be0) {α : K}
    (hα : InS l σ be0 α) (n : ℕ) : InS l σ be0 ((n : K) * α) := by sorry
