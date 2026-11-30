-- Prove2me | solution 1 for SoberonConvexBody.one_sub_one_sub_pow_four_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:09:51.888163+00:00
-- url     : https://prove2.me/submissions/bdc6c63c-b329-4345-876b-b2a2e2164e65

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {delta : ℝ} (_h0 : 0 ≤ delta) (_h1 : delta ≤ 1) :
    1 - (1 - delta)^4 ≤ 4 * delta := by
  have hq : 0 ≤ delta^2 * (6 - 4 * delta + delta^2) := by
    have hpoly : 0 ≤ 6 - 4 * delta + delta^2 := by
      nlinarith [sq_nonneg (delta - 2)]
    exact mul_nonneg (sq_nonneg delta) hpoly
  nlinarith
end SoberonConvexBody
