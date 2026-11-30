-- Prove2me | Theorems.hex_39.hex_43.Thm_EuclideanSpace_proj_apply
-- name    : EuclideanSpace.proj_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:56.968365+00:00
-- url     : https://prove2.me/theorems/39432564-eef6-4b5c-bbcb-48b3a2b44a4b
-- title:
--   Euclidean Space: proj apply
-- statement:
--   The source theorem `EuclideanSpace.proj_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/WithLp.lean#L13-L15

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal

@[simp]
theorem EuclideanSpace.proj_apply {ι 𝕜 : Type*} [RCLike 𝕜] {i : ι} (x : EuclideanSpace 𝕜 ι) :
    proj i x = x i := by sorry
