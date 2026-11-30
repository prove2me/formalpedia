-- Prove2me | Theorems.hex_39.hex_a2.Thm_RationalPolytope_short_integer_separating_hyperplane
-- name    : RationalPolytope.short_integer_separating_hyperplane
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:12:20.498003+00:00
-- url     : https://prove2.me/theorems/39a27dfa-d72b-4827-a1c0-9c07d5fedda3
-- title:
--   Uniform short integer separators from vertex encoding bounds
-- statement:
--   For the convex hull of a finite rational set whose extreme points have encodings of length at most v, each exterior real point is strictly separated by an integral inequality. In dimension n the coordinate bit length is bounded by (n+1)²+1+2v(n+1), including the offset. The whole canonical separation answer is polynomial in n and v, independent of the number of vertices, the query, and the affine dimension.
-- source:
--   Strong separation from vertex complexity for HMBinPacking Lemma 6; bounded integer directions and Cramer's rule.

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_28.hex_54.Def_HMBinPacking_Casts

open ExponomialAssortment.FPTAS (encodeRat)

namespace RationalPolytope

theorem short_integer_separating_hyperplane {n : ℕ} (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (z : Fin n → ℝ) (hz : z ∉ convexHull ℝ (HMBinPacking.qCast '' V)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    ∃ (a : Fin n → ℤ) (b : ℤ),
      (∀ i, (a i).natAbs.size ≤ k) ∧ b.natAbs.size ≤ k ∧
      (∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), ∑ i, (a i:ℝ)*x i ≤ (b:ℝ)) ∧
      (b:ℝ) < ∑ i, (a i:ℝ)*z i ∧
      (false :: (HMBinPacking.encVec (fun i=>(a i:ℚ)) ++ encodeRat (b:ℚ))).length ≤
        (n+1)*(2*k+5)+1 := by sorry

end RationalPolytope
