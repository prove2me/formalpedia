-- Prove2me | solution 2 for BookProof.FriedrichsSquare.coe_factorRel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:50.317523+00:00
-- url     : https://prove2.me/submissions/a34cfbbd-d6c6-4d6e-8597-23785ea4728a

-- Generated from ChapterFriedrichsSquareFactorization.lean — theorem BookProof.FriedrichsSquare.coe_factorRel
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_a3.hex_04.Def_ChapterFriedrichsSquareFactorization
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
open BookProof.ClosureUniqueness
open BookProof.FriedrichsSquare



open BookProof.FarisLavine BookProof.EsaClosure BookProof.ClosureUniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
theorem solution (A : D →ₗ[ℂ] F) : (factorRel A : Set (F × F)) = factorGraph A := by 
  rfl
