-- Prove2me | solution 4 for ContinuousBilinForm.inner_apply_u0027__p2m_961704a73e75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:14:44.570478+00:00
-- url     : https://prove2.me/submissions/367ae59a-1143-4722-9780-f24fdaadc129

import Definitions.hex_91.hex_d9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F006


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
theorem solution (x : E) : ContinuousBilinForm.inner E x = fun y ↦ ⟪x, y⟫_ℝ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ContinuousBilinForm.inner; first | rfl | ring | abel | norm_num | simp_all | grind)
