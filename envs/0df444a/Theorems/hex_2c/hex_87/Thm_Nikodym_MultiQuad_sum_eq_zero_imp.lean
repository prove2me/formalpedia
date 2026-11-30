-- Prove2me | Theorems.hex_2c.hex_87.Thm_Nikodym_MultiQuad_sum_eq_zero_imp
-- name    : Nikodym.MultiQuad.sum_eq_zero_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:56:07.4256+00:00
-- url     : https://prove2.me/theorems/2c87d26a-5d7a-595d-a01c-ad19789b6e54
-- title:
--   Multi Quad: sum eq zero imp
-- statement:
--   Blueprint K01 (coefficient form over `Finset ℕ`): a vanishing `ℚ`-linear combination of the
--   `√(∏ T)`, `T ⊆ s`, has all coefficients zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L247-L305
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L247-L305

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.sum_eq_zero_imp (s : Finset ℕ) : Admissible s → ∀ c : Finset ℕ → ℚ,
    ∑ T ∈ s.powerset, (c T : ℝ) * sqrtProd T = 0 → ∀ T ∈ s.powerset, c T = 0 := by sorry
