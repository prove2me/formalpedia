-- Prove2me | solution 4 for ContinuousBilinForm.ofMatrix_apply_u0027__p2m_333d2dbcde5d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:55.658727+00:00
-- url     : https://prove2.me/submissions/b11b6149-0d84-45f1-888f-eb6aa63ba575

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
theorem solution (x y : E) : ofMatrix M b x y = M.toBilin b x y := by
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
  | (try unfold ofMatrix; try unfold M.toBilin; first | rfl | ring | abel | norm_num | simp_all | grind)
