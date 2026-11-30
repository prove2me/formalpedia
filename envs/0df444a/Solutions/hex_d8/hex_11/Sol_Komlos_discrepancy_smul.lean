-- Prove2me | solution 1 for Komlos.discrepancy_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:34:22.350053+00:00
-- url     : https://prove2.me/submissions/433b0a31-bb51-4b2d-870c-6659e27e308b

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Theorems.hex_f1.hex_54.Thm_Komlos_colouringDiscrepancy_smul

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution (c : ℝ) (A : Matrix m n ℝ) : discrepancy (c • A) = |c| * discrepancy A := by
  simp_rw [discrepancy, colouringDiscrepancy_smul, Real.mul_iInf_of_nonneg (abs_nonneg c)]
end Komlos
