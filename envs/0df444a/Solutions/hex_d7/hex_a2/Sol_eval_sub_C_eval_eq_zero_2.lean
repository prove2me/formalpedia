-- Prove2me | solution 2 for eval_sub_C_eval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:34.699967+00:00
-- url     : https://prove2.me/submissions/e33a5934-d89b-4c40-a524-3b2206a484b0

import Definitions.hex_68.hex_f2.Def_Operator_Crouzeix_ScalarCompanionBoundary
import Mathlib.Algebra.Polynomial.FieldDivision
import Definitions.hex_1f.hex_29.Def_Operator_Crouzeix_ScalarCompanionPlemelj
set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Interval Real
theorem solution (p : Polynomial ℂ) (xi : ℂ) :
    Polynomial.eval xi (p - Polynomial.C (Polynomial.eval xi p)) = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
