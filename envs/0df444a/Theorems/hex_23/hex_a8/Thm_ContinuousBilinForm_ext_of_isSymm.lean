-- Prove2me | Theorems.hex_23.hex_a8.Thm_ContinuousBilinForm_ext_of_isSymm
-- name    : ContinuousBilinForm.ext_of_isSymm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:01:16.565758+00:00
-- url     : https://prove2.me/theorems/23a83ff9-715b-42ef-9f72-7e82f2481746
-- title:
--   Continuous Bilin Form: ext of is Symm
-- statement:
--   The source theorem `ContinuousBilinForm.ext_of_isSymm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L70-L75

import Definitions.hex_44.hex_23.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F001


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)



variable {f}

theorem ContinuousBilinForm.ext_of_isSymm {g : ContinuousBilinForm 𝕜 E} (hf : IsSymm f) (hg : IsSymm g)
    (h : ∀ x, f x x = g x x) : f = g := by sorry
