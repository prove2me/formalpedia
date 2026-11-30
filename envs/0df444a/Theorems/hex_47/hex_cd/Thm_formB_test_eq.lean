-- Prove2me | Theorems.hex_47.hex_cd.Thm_formB_test_eq
-- name    : formB_test_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:21:34.809765+00:00
-- url     : https://prove2.me/theorems/47cdb30d-50ed-5039-90f9-2ea25f51a14a
-- title:
--   form B test eq: form B test eq
-- statement:
--   `B(p, q) = -∫ p Δ(Gq)` written through the Green potential.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8290-L8293
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8290-L8293

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem formB_test_eq {p q : ℂ → ℝ} (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    formB p q = ∫ x in ball (0 : ℂ) 1, p x * greenPot q x := by sorry
