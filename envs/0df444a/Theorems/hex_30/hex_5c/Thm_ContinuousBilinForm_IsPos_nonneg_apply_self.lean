-- Prove2me | Theorems.hex_30.hex_5c.Thm_ContinuousBilinForm_IsPos_nonneg_apply_self
-- name    : ContinuousBilinForm.IsPos.nonneg_apply_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:57:24.728042+00:00
-- url     : https://prove2.me/theorems/305ce2b2-bb77-425b-88bd-e880a7f3afb6
-- title:
--   Continuous Bilin Form Is Pos: nonneg apply self
-- statement:
--   The source theorem `ContinuousBilinForm.IsPos.nonneg_apply_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L193-L194

import Definitions.hex_ae.hex_8e.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F004


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix

section ofMatrix

variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

end ofMatrix

end Matrix





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

variable {f} in
theorem ContinuousBilinForm.IsPos.nonneg_apply_self (hf : IsPos f) (x : E) : 0 ≤ f x x := by sorry
