-- Prove2me | solution 3 for Corless.charmatrix_T
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:34.500233+00:00
-- url     : https://prove2.me/submissions/51b6acc5-bd73-44d0-b753-11e9741034b5

module
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Definitions.hex_cf.hex_7d.Def_LeanPool_CorlessNilpotent_Main
public import Definitions.hex_fb.hex_cc.Def_LeanPool_CorlessNilpotent_Matrix
set_option autoImplicit true
@[expose] public section
public section
open Polynomial Matrix
open Corless
theorem solution (m : ℕ) (u : ℕ → ℂ) : charmatrix (T m u) = CM m u := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold charmatrix; first | rfl | omega | ring | norm_num | simp_all | grind)
