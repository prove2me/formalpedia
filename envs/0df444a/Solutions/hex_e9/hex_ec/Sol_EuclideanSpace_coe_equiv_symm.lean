-- Prove2me | solution 1 for EuclideanSpace.coe_equiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:14:56.277154+00:00
-- url     : https://prove2.me/submissions/ddcb9d1e-69d0-44ad-9462-fbb09ac988fd

import Mathlib

open WithLp ENNReal

theorem solution {ι 𝕜 : Type*} [RCLike 𝕜] :
    ⇑(EuclideanSpace.equiv ι 𝕜).symm = toLp 2 := by aesop

