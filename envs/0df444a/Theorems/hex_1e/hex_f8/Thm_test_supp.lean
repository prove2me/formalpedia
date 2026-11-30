-- Prove2me | Theorems.hex_1e.hex_f8.Thm_test_supp
-- name    : test_supp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:06.400418+00:00
-- url     : https://prove2.me/theorems/1ef8832b-118d-4ba8-acc1-322a549ccefc
-- title:
--   test supp: test supp
-- statement:
--   The test supp construction uses the test supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8231-L8238
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8231-L8238

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}

theorem test_supp (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ x, ρ₀ < ‖x‖ → q x = 0 := by sorry
