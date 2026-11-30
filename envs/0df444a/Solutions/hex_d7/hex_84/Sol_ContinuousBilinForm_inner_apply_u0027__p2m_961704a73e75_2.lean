-- Prove2me | solution 2 for ContinuousBilinForm.inner_apply_u0027__p2m_961704a73e75
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:51.504195+00:00
-- url     : https://prove2.me/submissions/b3d58670-eeac-4dae-b5ac-746ad3ed5d80

import Definitions.hex_91.hex_d9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F006
import Mathlib.Tactic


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



section NormedSpace

variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)

section IsPosSemidef

variable {f}

variable (f)

variable {f} [Fintype n] [DecidableEq n]

end IsPosSemidef

end NormedSpace



variable [InnerProductSpace ℝ E]

open scoped InnerProductSpace

theorem _root_.solution (x : E) : ContinuousBilinForm.inner E x = fun y ↦ ⟪x, y⟫_ℝ  := by
  rfl


