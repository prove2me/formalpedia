-- Prove2me | Theorems.hex_03.hex_cb.Thm_mme_dwz_square_componentBase_pos
-- name    : mme_dwz_square_componentBase_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-08-26T07:10:19.757607+00:00
-- url     : https://prove2.me/theorems/03cb5cfb-76f1-4892-b3ba-d9b110e670f9
-- title:
--   Every Table-2 component base is positive
-- statement:
--   For every real tau and every one of the fifteen level-two component slots in Duan--Wu--Zhou Table 2, the specialized component-value base is strictly positive. This includes the scalar, rectangular, central, restricted-splitting, and rotated coupled constituents.
-- source:
--   Ran Duan, Hongxun Wu, and Renfei Zhou, Faster Matrix Multiplication via Asymmetric Hashing, Section 6.3 and Table 2 component values, PDF pp. 59-60; https://arxiv.org/abs/2210.10173.

import Mathlib.Tactic
import Definitions.hex_63.hex_88.Def_mme_dwz_square_data

open MME.DWZSquare

set_option autoImplicit false

theorem mme_dwz_square_componentBase_pos (tau : ℝ) (s : Fin 15) :
    0 < componentBase tau s := by sorry
