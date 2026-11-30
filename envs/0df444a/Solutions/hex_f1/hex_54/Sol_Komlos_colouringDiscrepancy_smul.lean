-- Prove2me | solution 1 for Komlos.colouringDiscrepancy_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:27:06.020695+00:00
-- url     : https://prove2.me/submissions/3becfd3a-157b-4ba8-83fd-0fede110a02a

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution (c : ℝ) (A : Matrix m n ℝ) (χ : n → ℝ) :
    colouringDiscrepancy (c • A) χ = |c| * colouringDiscrepancy A χ := by
  rw [colouringDiscrepancy, smul_mulVec, norm_smul, Real.norm_eq_abs, colouringDiscrepancy]
end Komlos
