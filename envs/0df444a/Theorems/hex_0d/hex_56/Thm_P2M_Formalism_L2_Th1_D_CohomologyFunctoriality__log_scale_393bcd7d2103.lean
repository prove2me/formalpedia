-- Prove2me | Theorems.hex_0d.hex_56.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__log_scale_393bcd7d2103
-- name    : P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__log_scale_393bcd7d2103
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:01:54.880586+00:00
-- url     : https://prove2.me/theorems/0d560d59-4118-570b-b198-e01be3bd6c1f
-- title:
--   P2 M Formalism L2 Th1 D Cohomology Functoriality  log scale 393bcd7d2103: P2 M Formalism L2 Th1 D Cohomology Functoriality  log scale 393bcd7d2103
-- statement:
--   The P2 M Formalism L2 Th1 D Cohomology Functoriality  log scale 393bcd7d2103 construction uses the P2 M Formalism L2 Th1 D Cohomology Functoriality  log scale 393bcd7d2103 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ThetaIntegerIsSSubstitution.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ThetaIntegerIsSSubstitution.lean#L100-L118

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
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
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
open Formalism.L2.Th1.D.CohomologyFunctoriality₂
open Formalism.InvariantFactorPaths.G7 Formalism.InvariantFactorPaths.G7.ScaledSeriesSubstitution

theorem P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__log_scale_393bcd7d2103 {K : Type} [Field K] (p : ℕ) (ϖ : K) (μ : PowerSeries K)
    (h0 : PowerSeries.constantCoeff μ = 0)
    (h1 : (PowerSeries.subst μ (lamF p ϖ) : PowerSeries K) = PowerSeries.X) :
    (PowerSeries.subst (PowerSeries.C ϖ * μ) (lgF K p) : PowerSeries K) =
      PowerSeries.C ϖ * PowerSeries.X := by sorry

alias «Formalism».«L2».«Th1».«D».«CohomologyFunctoriality₂».«log_scale» := P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__log_scale_393bcd7d2103
