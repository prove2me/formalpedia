-- Prove2me | Theorems.hex_15.hex_17.Thm_exists_orth_test
-- name    : exists_orth_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:33.926247+00:00
-- url     : https://prove2.me/theorems/1517357d-9842-521e-bbb4-bc84c9203167
-- title:
--   exists orth test: exists orth test
-- statement:
--   A nonzero element of a `j`-dimensional space of test functions with `a ψ ⊥ e₀, …, e_{c-1}`
--   for `c < j`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L9050-L9074
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L9050-L9074

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem exists_orth_test (hw : WeightOK a A) {V : Submodule ℝ (ℂ → ℝ)}
    (hV : V ≤ testFunctions (ball 0 1)) {j c : ℕ} (hVj : Module.finrank ℝ V = j) (hc : c < j)
    (e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ∃ (ψ : ℂ → ℝ) (hψV : ψ ∈ V), ψ ≠ 0 ∧ ∀ l < c, ⟪e l, weightLp hw (hV hψV)⟫_ℝ = 0 := by sorry
