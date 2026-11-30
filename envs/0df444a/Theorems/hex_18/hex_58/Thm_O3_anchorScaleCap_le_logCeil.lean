-- Prove2me | Theorems.hex_18.hex_58.Thm_O3_anchorScaleCap_le_logCeil
-- name    : O3.anchorScaleCap_le_logCeil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:24.617355+00:00
-- url     : https://prove2.me/theorems/185864da-fb8c-462a-8f3b-1bcc6153d72b
-- title:
--   O3: anchor Scale Cap le log Ceil
-- statement:
--   The first dyadic scale dominating `L` occurs no later than the exact
--   source base-two ceiling.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L29-L40
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L29-L40

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
open O3
open Stage3Anchor

theorem O3.anchorScaleCap_le_logCeil {M₀ L : ℝ}
    (hM₀ : 0 < M₀) (hL : 0 < L) :
    anchorScaleCap M₀ L hM₀ ≤ Nat.ceil (Real.logb 2 (L / M₀)) := by sorry
