-- Prove2me | Theorems.hex_08.hex_a8.Thm_P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_sub__5dbcde3851b5
-- name    : P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_sub__5dbcde3851b5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:00:05.934273+00:00
-- url     : https://prove2.me/theorems/08a8fc49-6981-5bda-ad59-cb03b20ffbba
-- title:
--   P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst sub  5dbcde3851b5: P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst sub  5dbcde3851b5
-- statement:
--   The P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst sub  5dbcde3851b5 construction uses the P2 M Formalism Main Notions DIV Bridge Letter Log Integrality subst sub  5dbcde3851b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L118-L120

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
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

theorem P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_sub__5dbcde3851b5 {b : σ → MvPowerSeries τ K} (hb : MvPowerSeries.HasSubst b) (f g : MvPowerSeries σ K) :
    MvPowerSeries.subst b (f - g) = MvPowerSeries.subst b f - MvPowerSeries.subst b g := by sorry

alias «Formalism».«MainNotions».«DIV».«Bridge».«LetterLogIntegrality».«subst_sub'» := P2M_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_subst_sub__5dbcde3851b5
