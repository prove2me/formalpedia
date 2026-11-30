-- Prove2me | Theorems.hex_2c.hex_03.Thm_test_mul_smooth
-- name    : test_mul_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:40.130062+00:00
-- url     : https://prove2.me/theorems/2c03daa0-04b5-5a2c-8c11-cad2aa40aac1
-- title:
--   test mul smooth: test mul smooth
-- statement:
--   A test function times a function smooth on the disk is a test function.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8384-L8398
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8384-L8398

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}

theorem test_mul_smooth (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) {ρ : ℂ → ℝ}
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (ball 0 1)) :
    (fun x => ρ x * ψ x) ∈ testFunctions (ball (0 : ℂ) 1) := by sorry
