-- Prove2me | Theorems.hex_2d.hex_33.Thm_Nikodym_MultiQuad_sum_intCast_mul_sqrt_prod_eq_zero
-- name    : Nikodym.MultiQuad.sum_intCast_mul_sqrt_prod_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:14.234543+00:00
-- url     : https://prove2.me/theorems/2d3354f5-267c-4524-a537-a76c2bcecab3
-- title:
--   Multi Quad: sum int Cast mul sqrt prod eq zero
-- statement:
--   Blueprint K01, coefficient form over `ℤ`: a vanishing integer combination of the
--   `√(∏_{j ∈ S} r j)` has all coefficients zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L396-L403
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L396-L403

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sum_intCast_mul_sqrt_prod_eq_zero
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (c : Finset (Fin m) → ℤ)
    (hc : ∑ S, (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) = 0) : c = 0 := by sorry
