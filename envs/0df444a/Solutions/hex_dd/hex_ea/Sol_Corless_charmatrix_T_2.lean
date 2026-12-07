-- Prove2me | solution 2 for Corless.charmatrix_T
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:32.290583+00:00
-- url     : https://prove2.me/submissions/055a12aa-99a9-4fc2-8364-b151870042b8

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
