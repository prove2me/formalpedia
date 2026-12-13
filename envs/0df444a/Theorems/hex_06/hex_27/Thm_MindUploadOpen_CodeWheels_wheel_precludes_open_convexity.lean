-- Prove2me | Theorems.hex_06.hex_27.Thm_MindUploadOpen_CodeWheels_wheel_precludes_open_convexity
-- name    : MindUploadOpen.CodeWheels.wheel_precludes_open_convexity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:44:50.404478+00:00
-- url     : https://prove2.me/theorems/0627fb64-a2cf-5b8f-8a49-9b8a72b219a9
-- title:
--   A neural code with a wheel has no open convex realization
-- statement:
--   A finite neural code with a wheel has no open convex realization in any positive finite dimension.
-- source:
--   Ruys de Perez, Matusevich, Shiu, Wheels: A new criterion for non-convexity of neural codes, Advances in Applied Mathematics 150 (2023), 102567. https://arxiv.org/html/2108.04995v2 . Continued as conjectures in Ahmed et al. (2025), Remark 3.25: https://arxiv.org/html/2510.20323v1 . Theorem 3.4: known non-convexity obstruction.

import Definitions.hex_64.hex_d5.Def_MOP_CodeWheels

theorem MindUploadOpen.CodeWheels.wheel_precludes_open_convexity
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.CodeWheels.HasWheel C) :
    ¬ MindUploadOpen.ConvexCodes.OpenConvex n C := by
  sorry
