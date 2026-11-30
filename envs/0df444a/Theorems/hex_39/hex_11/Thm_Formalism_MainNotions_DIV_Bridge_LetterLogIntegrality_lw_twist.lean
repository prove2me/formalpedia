-- Prove2me | Theorems.hex_39.hex_11.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_lw_twist
-- name    : Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.lw_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:29:15.595053+00:00
-- url     : https://prove2.me/theorems/3911cab7-77df-46d3-9e1a-881c7ee559ee
-- title:
--   Letter Log Integrality: lw twist
-- statement:
--   The Letter Log Integrality construction uses the lw twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LetterLogIntegrality.lean#L61-L69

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

theorem Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.lw_twist (l d : ℕ) [Fact l.Prime] [NeZero d] (ζ : ℂ_[l]) (s : ZMod d) : ζ ^ lw l s = product_zeroth_first_parts.twist l d ζ s := by sorry
