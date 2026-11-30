-- Prove2me | Theorems.hex_1c.hex_0a.Thm_test_bddSupp
-- name    : test_bddSupp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:36.946112+00:00
-- url     : https://prove2.me/theorems/1c0a2c05-af55-5f12-8288-d2d1ed3891ac
-- title:
--   test bdd Supp: test bdd Supp
-- statement:
--   The test bdd Supp construction uses the test bdd Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8240-L8244
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8240-L8244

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

theorem test_bddSupp (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    ∃ M ρ₀, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ BddSupp q M ρ₀ := by sorry
