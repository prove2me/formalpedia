-- Prove2me | Theorems.hex_1e.hex_89.Thm_ContinuousBilinForm_ext_basis
-- name    : ContinuousBilinForm.ext_basis
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:01:04.298968+00:00
-- url     : https://prove2.me/theorems/1e89747a-f8ee-42d0-9e7f-9ee943e94d2b
-- title:
--   Continuous Bilin Form: ext basis
-- statement:
--   The source theorem `ContinuousBilinForm.ext_basis` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L41-L48

import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

theorem ContinuousBilinForm.ext_basis {f g : ContinuousBilinForm 𝕜 E} (h : ∀ i, ∀ j, f (b i) (b j) = g (b i) (b j)) :
    f = g := by sorry
