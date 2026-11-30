-- Prove2me | solution 2 for ContinuousBilinForm.ofMatrix_apply_u0027__p2m_333d2dbcde5d
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:40.532763+00:00
-- url     : https://prove2.me/submissions/9bb421ae-6be8-4d91-b090-c983fa61f15a

import Definitions.hex_4e.hex_1b.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F003
import Mathlib.Tactic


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

theorem _root_.solution (x y : E) : ofMatrix M b x y = M.toBilin b x y  := by
  rfl


