-- Prove2me | Theorems.hex_0c.hex_8b.Thm_Formalism_ExponentWindows_eq_zero_of_isDistinguishedAt_mul
-- name    : Formalism.ExponentWindows.eq_zero_of_isDistinguishedAt_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:46:25.285003+00:00
-- url     : https://prove2.me/theorems/0c8b001c-310f-4b23-b233-d063f6efbc79
-- title:
--   Exponent Windows: eq zero of is Distinguished At mul
-- statement:
--   The Exponent Windows construction uses the eq zero of is Distinguished At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Descent.lean#L40-L45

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

theorem Formalism.ExponentWindows.eq_zero_of_isDistinguishedAt_mul {I : Ideal O} [IsAdicComplete I O] (hI : I ≠ ⊤)
    {E : Polynomial O} (hE : E.IsDistinguishedAt I) {q : PowerSeries O} {r : Polynomial O}
    (hr : r.degree < E.natDegree) (h : (E : PowerSeries O) * q = r) : r = 0 := by sorry
