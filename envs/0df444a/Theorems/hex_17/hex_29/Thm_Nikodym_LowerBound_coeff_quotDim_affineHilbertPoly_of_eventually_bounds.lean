-- Prove2me | Theorems.hex_17.hex_29.Thm_Nikodym_LowerBound_coeff_quotDim_affineHilbertPoly_of_eventually_bounds
-- name    : Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly_of_eventually_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:36:57.152083+00:00
-- url     : https://prove2.me/theorems/172923cf-3ff6-5cd2-a040-eef923aa9c64
-- title:
--   Lower Bound: coeff quot Dim affine Hilbert Poly of eventually bounds
-- statement:
--   Blueprint A04′: under the eventual two-sided bound, the coefficient of `X ^ quotDim I` in
--   the affine Hilbert polynomial is `Δ / (quotDim I)!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L137-L141
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L137-L141

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly_of_eventually_bounds
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).coeff (quotDim I) = (Δ : ℚ) / (quotDim I).factorial := by sorry
