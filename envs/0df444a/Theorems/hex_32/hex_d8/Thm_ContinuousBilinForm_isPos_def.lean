-- Prove2me | Theorems.hex_32.hex_d8.Thm_ContinuousBilinForm_isPos_def
-- name    : ContinuousBilinForm.isPos_def
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:07:14.841522+00:00
-- url     : https://prove2.me/theorems/32d828f1-9c18-4e77-a539-783202e8b6bc
-- title:
--   Continuous Bilin Form: is Pos def
-- statement:
--   The source theorem `ContinuousBilinForm.isPos_def` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L182-L184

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

theorem ContinuousBilinForm.isPos_def : f.IsPos ↔ ∀ x, 0 ≤ RCLike.re (f x x) := by sorry
