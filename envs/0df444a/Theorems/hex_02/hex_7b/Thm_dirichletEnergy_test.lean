-- Prove2me | Theorems.hex_02.hex_7b.Thm_dirichletEnergy_test
-- name    : dirichletEnergy_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:34.235252+00:00
-- url     : https://prove2.me/theorems/027b1843-1d4a-48cf-bb91-8d29366909a6
-- title:
--   dirichlet Energy test: dirichlet Energy test
-- statement:
--   The dirichlet Energy test construction uses the dirichlet Energy test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8947-L8958
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8947-L8958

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

theorem dirichletEnergy_test {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    dirichletEnergy ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2) := by sorry
