-- Prove2me | Theorems.hex_00.hex_f4.Thm_Formalism_ExponentWindows_coe_eq_sum_fin
-- name    : Formalism.ExponentWindows.coe_eq_sum_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:46:05.232287+00:00
-- url     : https://prove2.me/theorems/00f460cf-62c4-42ae-adfe-4ed55a61ec9b
-- title:
--   Exponent Windows: coe eq sum fin
-- statement:
--   The Exponent Windows construction uses the coe eq sum fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L60-L83

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.coe_eq_sum_fin {d : ℕ} {r : Polynomial O} (hr : r.degree < d) :
    (r : PowerSeries O) = ∑ i : Fin d, C (r.coeff i) * X ^ (i : ℕ) := by sorry
