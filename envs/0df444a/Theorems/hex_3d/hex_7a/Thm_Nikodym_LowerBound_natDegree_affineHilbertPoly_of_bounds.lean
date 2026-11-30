-- Prove2me | Theorems.hex_3d.hex_7a.Thm_Nikodym_LowerBound_natDegree_affineHilbertPoly_of_bounds
-- name    : Nikodym.LowerBound.natDegree_affineHilbertPoly_of_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:07.986776+00:00
-- url     : https://prove2.me/theorems/3d7ac732-4cc6-4d7b-9328-5ac7777488b4
-- title:
--   Lower Bound: nat Degree affine Hilbert Poly of bounds
-- statement:
--   Blueprint A04′: `natDegree (affineHilbertPoly I) = quotDim I` from the two-sided bound
--   `∑ i, (t - e i + k).choose k ≤ hilbert I t ≤ Δ * (t + k).choose k` at every `t`, with `0 < Δ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L195-L200
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L195-L200

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.natDegree_affineHilbertPoly_of_bounds (hΔ : 0 < Δ)
    (hlow : ∀ t, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).natDegree = quotDim I := by sorry
