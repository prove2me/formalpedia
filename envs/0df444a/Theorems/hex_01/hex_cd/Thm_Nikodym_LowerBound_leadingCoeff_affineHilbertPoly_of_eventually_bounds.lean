-- Prove2me | Theorems.hex_01.hex_cd.Thm_Nikodym_LowerBound_leadingCoeff_affineHilbertPoly_of_eventually_bounds
-- name    : Nikodym.LowerBound.leadingCoeff_affineHilbertPoly_of_eventually_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:30:31.610653+00:00
-- url     : https://prove2.me/theorems/01cdf862-76c6-56cb-be58-4e6ad536c8fc
-- title:
--   Lower Bound: leading Coeff affine Hilbert Poly of eventually bounds
-- statement:
--   Blueprint A04′: under the eventual two-sided bound with `0 < Δ`, the leading coefficient of
--   the affine Hilbert polynomial is `degree I / (quotDim I)!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L166-L172
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L166-L172

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.leadingCoeff_affineHilbertPoly_of_eventually_bounds (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).leadingCoeff = (degree I : ℚ) / (quotDim I).factorial := by sorry
