-- Prove2me | Theorems.hex_22.hex_e1.Thm_ContinuousBilinForm_apply_eq_dotProduct_toMatrix_mulVec
-- name    : ContinuousBilinForm.apply_eq_dotProduct_toMatrix_mulVec
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:57:27.702679+00:00
-- url     : https://prove2.me/theorems/22e182d7-331c-48f0-ae78-4c08297ab052
-- title:
--   Continuous Bilin Form: apply eq dot Product to Matrix mul Vec
-- statement:
--   The source theorem `ContinuousBilinForm.apply_eq_dotProduct_toMatrix_mulVec` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L128-L136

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

theorem ContinuousBilinForm.apply_eq_dotProduct_toMatrix_mulVec (x y : E) :
    f x y = (b.repr x) ⬝ᵥ (f.toMatrix b) *ᵥ (b.repr y) := by sorry
