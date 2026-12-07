-- Prove2me | solution 3 for ContinuousBilinForm.ofMatrix_apply_u0027__p2m_333d2dbcde5d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:25.669668+00:00
-- url     : https://prove2.me/submissions/649568b8-6f9e-4f18-93fa-80d3071da213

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
