-- Prove2me | Theorems.hex_1a.hex_97.Thm_ContinuousBilinForm_isSymm_def
-- name    : ContinuousBilinForm.isSymm_def
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:09:08.78605+00:00
-- url     : https://prove2.me/theorems/1a9717d7-9e0b-5e93-96c7-1d135d417835
-- title:
--   Continuous Bilin Form: is Symm def
-- statement:
--   The source theorem `ContinuousBilinForm.isSymm_def` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L56-L58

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

theorem ContinuousBilinForm.isSymm_def : f.IsSymm ↔ ∀ x y, f x y = f y x := by sorry
