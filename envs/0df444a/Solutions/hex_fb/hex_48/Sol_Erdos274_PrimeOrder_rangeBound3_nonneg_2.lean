-- Prove2me | solution 2 for Erdos274.PrimeOrder.rangeBound3_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:25.498974+00:00
-- url     : https://prove2.me/submissions/d0324f53-e029-4ca4-99f6-f74252cd4f48

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
theorem solution (a b : ℕ) : 0 ≤ rangeBound3 a b := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
