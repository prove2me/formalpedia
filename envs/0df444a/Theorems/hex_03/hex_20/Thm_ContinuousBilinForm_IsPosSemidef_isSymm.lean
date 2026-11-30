-- Prove2me | Theorems.hex_03.hex_20.Thm_ContinuousBilinForm_IsPosSemidef_isSymm
-- name    : ContinuousBilinForm.IsPosSemidef.isSymm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:57:34.678871+00:00
-- url     : https://prove2.me/theorems/0320dcc5-ab6e-473f-819e-487c11b1e7f1
-- title:
--   Continuous Bilin Form Is Pos Semidef: is Symm
-- statement:
--   The source theorem `ContinuousBilinForm.IsPosSemidef.isSymm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L223-L223

import Definitions.hex_84.hex_12.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F005


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]

section RCLike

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

section IsPos

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

variable [Fintype n] [DecidableEq n]

end Real

end IsPos

end RCLike





variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)



variable {f}

theorem ContinuousBilinForm.IsPosSemidef.isSymm (hf : IsPosSemidef f) : IsSymm f := by sorry
