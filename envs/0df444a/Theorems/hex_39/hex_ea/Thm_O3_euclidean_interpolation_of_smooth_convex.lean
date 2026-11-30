-- Prove2me | Theorems.hex_39.hex_ea.Thm_O3_euclidean_interpolation_of_smooth_convex
-- name    : O3.euclidean_interpolation_of_smooth_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:36.906675+00:00
-- url     : https://prove2.me/theorems/39eaf9bc-e878-5044-9131-a0090488ae2b
-- title:
--   O3: euclidean interpolation of smooth convex
-- statement:
--   The exact Euclidean smooth-convex interpolation inequality.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage10EuclideanGuards.lean#L16-L92
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage10EuclideanGuards.lean#L16-L92

import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
set_option autoImplicit true
open O3

theorem O3.euclidean_interpolation_of_smooth_convex
    {d : ℕ} (P : AdmissibleInstance d 2) (x y : Vec d) :
    (lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ) / (2 * P.L) ≤
      P.f x - P.f y - pairing (P.grad y) (x - y) := by sorry
