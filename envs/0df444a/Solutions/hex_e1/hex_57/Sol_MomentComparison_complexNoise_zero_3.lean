-- Prove2me | solution 3 for MomentComparison.complexNoise_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:28:46.693257+00:00
-- url     : https://prove2.me/submissions/23fb41ac-ed5e-4e8e-9fd8-ed5e2a5d91b6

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold complexNoise; first | rfl | simp_all | ring | omega | grind | aesop)
