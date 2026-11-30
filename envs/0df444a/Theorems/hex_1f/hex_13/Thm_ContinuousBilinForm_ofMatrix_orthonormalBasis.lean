-- Prove2me | Theorems.hex_1f.hex_13.Thm_ContinuousBilinForm_ofMatrix_orthonormalBasis
-- name    : ContinuousBilinForm.ofMatrix_orthonormalBasis
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:11:14.677319+00:00
-- url     : https://prove2.me/theorems/1f13cb4f-f9c3-41e6-9544-202e6753645d
-- title:
--   Continuous Bilin Form: of Matrix orthonormal Basis
-- statement:
--   The source theorem `ContinuousBilinForm.ofMatrix_orthonormalBasis` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L159-L162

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

theorem ContinuousBilinForm.ofMatrix_orthonormalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : OrthonormalBasis n 𝕜 E) (i j : n) :
    ofMatrix M b.toBasis (b i) (b j) = M i j := by sorry
