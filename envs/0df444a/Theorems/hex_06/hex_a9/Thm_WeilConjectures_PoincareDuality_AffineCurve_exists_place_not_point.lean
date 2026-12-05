-- Prove2me | Theorems.hex_06.hex_a9.Thm_WeilConjectures_PoincareDuality_AffineCurve_exists_place_not_point
-- name    : WeilConjectures.PoincareDuality.AffineCurve.exists_place_not_point
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:22:43.8993+00:00
-- url     : https://prove2.me/theorems/06a90e36-04fa-5d05-aaed-ea5e334ed7e8
-- title:
--   An affine curve misses a place
-- statement:
--   A dense open $U$ of a complete curve which is affine misses at least one place of the function field.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.OpenDivisors
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]

theorem WeilConjectures.PoincareDuality.AffineCurve.exists_place_not_point :
    letI := ffAlg d
    ∃ v : Place k U.functionField, ∀ x : Points d, placeOf d x ≠ v := by sorry
