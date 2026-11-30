-- Prove2me | Theorems.hex_2a.hex_84.Thm_Polynomial_coeff_le_coeff_of_eventually_le
-- name    : Polynomial.coeff_le_coeff_of_eventually_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:36:51.012417+00:00
-- url     : https://prove2.me/theorems/2a848a96-60b3-567a-a802-eef5f41d1c69
-- title:
--   Polynomial: coeff le coeff of eventually le
-- statement:
--   Blueprint A04′ (polynomial lemmas): if `natDegree p, natDegree q ≤ n` and `p (t) ≤ q (t)`
--   for all large `t : ℕ`, then `p.coeff n ≤ q.coeff n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L64-L70
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L64-L70

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem Polynomial.coeff_le_coeff_of_eventually_le {p q : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (h : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) ≤ q.eval (t : ℚ)) :
    p.coeff n ≤ q.coeff n := by sorry
