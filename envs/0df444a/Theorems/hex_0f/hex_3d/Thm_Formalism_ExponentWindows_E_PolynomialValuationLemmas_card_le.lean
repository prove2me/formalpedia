-- Prove2me | Theorems.hex_0f.hex_3d.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_card_le
-- name    : Formalism.ExponentWindows.E.PolynomialValuationLemmas.card_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:39:03.25573+00:00
-- url     : https://prove2.me/theorems/0f3dce33-6708-5c3e-86bc-31fd0cfecb12
-- title:
--   Polynomial Valuation Lemmas: card le
-- statement:
--   The Polynomial Valuation Lemmas construction uses the card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/PolynomialEvaluationValuation.lean#L129-L138

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas

theorem Formalism.ExponentWindows.E.PolynomialValuationLemmas.card_le {JS : Finset ℤ} {K : ℕ} {a : Fin K → ℤ} {y : Fin K → ℕ} {R : ℕ}
    (h : InWindows JS K a y R) : (JS.erase 0).card ≤ ∑ k, y k := by sorry
