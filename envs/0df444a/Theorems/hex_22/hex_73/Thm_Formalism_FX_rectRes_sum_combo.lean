-- Prove2me | Theorems.hex_22.hex_73.Thm_Formalism_FX_rectRes_sum_combo
-- name    : Formalism.FX.rectRes_sum_combo
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:43:21.243869+00:00
-- url     : https://prove2.me/theorems/22730041-4957-4d1f-b6d4-679fe73c59e6
-- title:
--   FX: rect Res sum combo
-- statement:
--   The FX construction uses the rect Res sum combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LFunctionBounds/LFunctionBoundsProofs/RectResidue.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LFunctionBounds/LFunctionBoundsProofs/RectResidue.lean#L116-L121

import Definitions.hex_f4.hex_12.Def_Formalism_LFunctionBounds_ExpSumLowerBound
import Definitions.hex_81.hex_ce.Def_Formalism_LFunctionBounds_LFunctionBoundsProofs_RectResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
open Formalism Formalism.FX

theorem Formalism.FX.rectRes_sum_combo (P : Finset ℂ) (b A B C D : ℂ → ℂ) :
    ∑ p ∈ P, b p * (A p - B p + I * C p - I * D p) =
      ∑ p ∈ P, b p * A p - ∑ p ∈ P, b p * B p + I * ∑ p ∈ P, b p * C p - I * ∑ p ∈ P, b p * D p := by sorry
