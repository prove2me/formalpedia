-- Prove2me | Theorems.hex_18.hex_23.Thm_Nikodym_LowerBound_natDegree_le_and_coeff_of_eventually_bounds
-- name    : Nikodym.LowerBound.natDegree_le_and_coeff_of_eventually_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:26:36.272043+00:00
-- url     : https://prove2.me/theorems/1823d7ea-43dd-5435-852f-57019199404f
-- title:
--   Lower Bound: nat Degree le and coeff of eventually bounds
-- statement:
--   Blueprint A04′: under the eventual two-sided bound, `natDegree (affineHilbertPoly I) ≤ k`
--   and the coefficient of `X ^ k` is `Δ / k!`, where `k = quotDim I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L120-L133
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L120-L133

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.natDegree_le_and_coeff_of_eventually_bounds
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).natDegree ≤ quotDim I ∧
      (affineHilbertPoly I).coeff (quotDim I) = (Δ : ℚ) / (quotDim I).factorial := by sorry
