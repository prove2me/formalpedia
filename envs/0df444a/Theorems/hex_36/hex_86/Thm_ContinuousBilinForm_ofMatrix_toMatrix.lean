-- Prove2me | Theorems.hex_36.hex_86.Thm_ContinuousBilinForm_ofMatrix_toMatrix
-- name    : ContinuousBilinForm.ofMatrix_toMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:06.797887+00:00
-- url     : https://prove2.me/theorems/3686d497-43c8-4d8d-b77d-1e23f01859be
-- title:
--   Continuous Bilin Form: of Matrix to Matrix
-- statement:
--   The source theorem `ContinuousBilinForm.ofMatrix_toMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L168-L170

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_4e.hex_1b.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F003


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

section toMatrix

end toMatrix



variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

theorem ContinuousBilinForm.ofMatrix_toMatrix : (ofMatrix M b).toMatrix b = M := by sorry
