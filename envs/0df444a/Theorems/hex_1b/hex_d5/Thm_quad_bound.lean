-- Prove2me | Theorems.hex_1b.hex_d5.Thm_quad_bound
-- name    : quad_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:20:13.854512+00:00
-- url     : https://prove2.me/theorems/1bd517c0-c17e-5662-935a-498706259d04
-- title:
--   quad bound: quad bound
-- statement:
--   The quadratic-form estimate behind the upper bound.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L526-L576
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L526-L576

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem quad_bound {j : ℕ} (μ' : Fin j → ℝ) {ν η : ℝ} (hν : 0 < ν) (hμν : ∀ i, ν ≤ μ' i) (hη : 0 ≤ η)
    (E M : Fin j → Fin j → ℝ)
    (hE : ∀ i l, |E i l - if i = l then μ' i else 0| ≤ η)
    (hM : ∀ i l, |M i l - if i = l then μ' i ^ 2 else 0| ≤ η) (c : Fin j → ℝ) :
    ∑ i, ∑ l, c i * c l * E i l ≤ (∑ i, c i ^ 2 * μ' i ^ 2) / ν + η * j * ∑ i, c i ^ 2 ∧
    (∑ i, c i ^ 2 * μ' i ^ 2) - η * j * ∑ i, c i ^ 2 ≤ ∑ i, ∑ l, c i * c l * M i l ∧
    ν ^ 2 * ∑ i, c i ^ 2 ≤ ∑ i, c i ^ 2 * μ' i ^ 2 := by sorry
