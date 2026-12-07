-- Prove2me | solution 2 for EuclideanSpace.coe_equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:46.354486+00:00
-- url     : https://prove2.me/submissions/256de56e-4a56-408e-88a4-84fe51e06083

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal
theorem solution {ι 𝕜 : Type*} [RCLike 𝕜] :
    ⇑(EuclideanSpace.equiv ι 𝕜).symm = toLp 2 := by 
  rfl
