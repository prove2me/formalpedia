-- Prove2me | solution 2 for LowRankUnivariateSOS.dot_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:05:51.577931+00:00
-- url     : https://prove2.me/submissions/9403660a-2242-4818-8b54-aeec0a0bc011

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Definitions.hex_e7.hex_e6.Def_LowRankUnivariateSOS_PolynomialModel
import Definitions.hex_2f.hex_42.Def_LowRankUnivariateSOS_Socp
set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
variable {B : DotForm}
theorem solution (p : Poly) : B p 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
