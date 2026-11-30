-- Prove2me | Theorems.hex_41.hex_f2.Thm_Formalism_ExponentWindows_filt_eq_top_of_no_jump_below
-- name    : Formalism.ExponentWindows.filt_eq_top_of_no_jump_below
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:10:26.997652+00:00
-- url     : https://prove2.me/theorems/41f2e608-d461-43e8-ac1e-4109c2a0cc2b
-- title:
--   Exponent Windows: filt eq top of no jump below
-- statement:
--   The Exponent Windows construction uses the filt eq top of no jump below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Rounding.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Rounding.lean#L24-L29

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

theorem Formalism.ExponentWindows.filt_eq_top_of_no_jump_below (Fil : ℤ → Submodule K D) (hA : Antitone Fil) (lo : ℤ) (hlo : Fil lo = ⊤) (a : ℤ)
    (h : ∀ u, u < a → Fil u = Fil (u+1)) : ∀ u, u ≤ a → Fil u = ⊤ := by sorry
