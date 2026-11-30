-- Prove2me | Theorems.hex_3a.hex_ac.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_integral_subst_pr
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.integral_subst_pr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:21.34535+00:00
-- url     : https://prove2.me/theorems/3aac727a-c334-5d35-95ca-3d0c2dc0d48e
-- title:
--   One Letter Jet Kernel: integral subst pr
-- statement:
--   The One Letter Jet Kernel construction uses the integral subst pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L117-L124

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.integral_subst_pr (N0 N1 : ℕ) {K : Type} [NormedField K] {U : MvPowerSeries (V1 N0 N1) K}
    (hU : Integral U) :
    Integral (MvPowerSeries.subst (fun w : V1 N0 N1 => (MvPowerSeries.X w.2 : MvPowerSeries (Fin N0 × Fin N1) K)) U) := by sorry
