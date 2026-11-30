-- Prove2me | Theorems.hex_20.hex_78.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_coeff_subst_scale
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.coeff_subst_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:31:22.275731+00:00
-- url     : https://prove2.me/theorems/207887f0-243b-49a7-8329-a4e11371f25e
-- title:
--   Letter Log Integrality: coeff subst scale
-- statement:
--   The Letter Log Integrality construction uses the coeff subst scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L42-L59

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.coeff_subst_scale {σ K : Type} [Field K] [Fintype σ] [DecidableEq σ] (c : σ → K) (f : MvPowerSeries σ K)
    (m : σ →₀ ℕ) : MvPowerSeries.coeff m (MvPowerSeries.subst (fun s => MvPowerSeries.C (c s) * MvPowerSeries.X s) f) =
      (m.prod fun s k => c s ^ k) * MvPowerSeries.coeff m f := by sorry
