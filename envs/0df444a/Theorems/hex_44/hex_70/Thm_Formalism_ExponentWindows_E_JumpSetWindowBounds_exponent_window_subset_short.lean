-- Prove2me | Theorems.hex_44.hex_70.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_exponent_window_subset_short
-- name    : Formalism.ExponentWindows.E.JumpSetWindowBounds.exponent_window_subset_short
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:07.231784+00:00
-- url     : https://prove2.me/theorems/44701fb5-23fa-5b5d-8902-d3c06b6672ff
-- title:
--   Jump Set Window Bounds: exponent window subset short
-- statement:
--   The Jump Set Window Bounds construction uses the exponent window subset short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEFinal.lean#L95-L97

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries

theorem Formalism.ExponentWindows.E.JumpSetWindowBounds.exponent_window_subset_short {k : Kind} {g b i : ℤ} (hi : i ∈ win2 k g b) :
    (-g ≤ i ∧ i < -g + g) ∨ (st2 k g b ≤ i ∧ i < st2 k g b + g) := by sorry
