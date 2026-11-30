-- Prove2me | Theorems.hex_10.hex_90.Thm_P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_zero__57088affb967
-- name    : P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_zero__57088affb967
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:17.846162+00:00
-- url     : https://prove2.me/theorems/10909f15-e44f-4079-828d-a785505dc7b5
-- title:
--   P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst zero  57088affb967: P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst zero  57088affb967
-- statement:
--   The P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst zero  57088affb967 construction uses the P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst zero  57088affb967 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L122-L124

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_19.hex_1f.Thm_P2M_Formalism_G_LogP_subst_zero__b4a287294211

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
variable {σ τ K : Type} [Field K]

theorem P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_zero__57088affb967 {b : σ → MvPowerSeries τ K} (hb : MvPowerSeries.HasSubst b) :
    MvPowerSeries.subst b (0 : MvPowerSeries σ K) = 0 := by sorry

alias «Formalism».«MainNotions».«DIV».«Bridge».«LetterLogIntegrality».«subst_zero'» := P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_zero__57088affb967
