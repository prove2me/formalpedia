-- Prove2me | Theorems.hex_30.hex_32.Thm_Formalism_ExponentWindows_filt_eq_bot_of_no_jump_above
-- name    : Formalism.ExponentWindows.filt_eq_bot_of_no_jump_above
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:10:15.777562+00:00
-- url     : https://prove2.me/theorems/3032cd90-f8bd-4338-a659-9def418fe7bc
-- title:
--   Exponent Windows: filt eq bot of no jump above
-- statement:
--   The Exponent Windows construction uses the filt eq bot of no jump above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Rounding.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Rounding.lean#L31-L36

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D]

theorem Formalism.ExponentWindows.filt_eq_bot_of_no_jump_above (Fil : ℤ → Submodule K D) (hA : Antitone Fil) (hi : ℤ) (hhi : Fil hi = ⊥) (a : ℤ)
    (h : ∀ u, a ≤ u → Fil u = Fil (u+1)) : ∀ u, a ≤ u → Fil u = ⊥ := by sorry
