-- Prove2me | solution 3 for EuclideanSpace.coe_equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:31.397487+00:00
-- url     : https://prove2.me/submissions/1bb62a16-8a90-43d8-ba12-5b6ad46ca7fd

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal
theorem solution {ι 𝕜 : Type*} [RCLike 𝕜] :
    ⇑(EuclideanSpace.equiv ι 𝕜).symm = toLp 2 := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
