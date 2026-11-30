-- Prove2me | Theorems.hex_0c.hex_12.Thm_Nikodym_LowerBound_eventually_between_of_eventually_bounds
-- name    : Nikodym.LowerBound.eventually_between_of_eventually_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:20.302554+00:00
-- url     : https://prove2.me/theorems/0c12177c-c574-55f7-84ca-3ce28d730516
-- title:
--   Lower Bound: eventually between of eventually bounds
-- statement:
--   Blueprint A04′: the eventual sandwich `lowerPoly ≤ affineHilbertPoly I ≤ C Δ * choosePoly`
--   along `ℕ`, from the two-sided bound on the Hilbert function and `hilbert I t = p.eval t` for
--   large `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L107-L116
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L107-L116

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.eventually_between_of_eventually_bounds
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    ∀ᶠ t : ℕ in atTop,
      (lowerPoly (quotDim I) e).eval (t : ℚ) ≤ (affineHilbertPoly I).eval (t : ℚ) ∧
        (affineHilbertPoly I).eval (t : ℚ) ≤ (C (Δ : ℚ) * choosePoly (quotDim I)).eval (t : ℚ) := by sorry
