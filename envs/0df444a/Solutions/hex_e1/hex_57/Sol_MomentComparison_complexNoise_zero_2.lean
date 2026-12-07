-- Prove2me | solution 2 for MomentComparison.complexNoise_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:36:55.989671+00:00
-- url     : https://prove2.me/submissions/9b63f90c-9194-4089-a0e2-de8e1a09dc09

module
public import Definitions.hex_26.hex_f0.Def_MomentComparison_Walsh
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
import all Definitions.hex_ed.hex_88.Def_MomentComparison_Basic
public import Definitions.hex_61.hex_91.Def_MomentComparison_NoisePolynomial
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MomentComparison
open Finset
theorem solution (w : ℂ) (f : Cube 0 → ℂ) (x : Cube 0) :
    complexNoise w f x = f x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
