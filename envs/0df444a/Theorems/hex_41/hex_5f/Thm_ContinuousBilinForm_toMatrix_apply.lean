-- Prove2me | Theorems.hex_41.hex_5f.Thm_ContinuousBilinForm_toMatrix_apply
-- name    : ContinuousBilinForm.toMatrix_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:13:07.113525+00:00
-- url     : https://prove2.me/theorems/415fd6b6-0f2c-5917-88a5-2497acbb83d1
-- title:
--   Continuous Bilin Form: to Matrix apply
-- statement:
--   The source theorem `ContinuousBilinForm.toMatrix_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L115-L117

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002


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



variable [Fintype n] [DecidableEq n]

@[simp]
theorem ContinuousBilinForm.toMatrix_apply (i j : n) : f.toMatrix b i j = f (b i) (b j) := by sorry
