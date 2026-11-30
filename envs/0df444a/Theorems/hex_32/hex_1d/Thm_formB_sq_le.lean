-- Prove2me | Theorems.hex_32.hex_1d.Thm_formB_sq_le
-- name    : formB_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:15.884661+00:00
-- url     : https://prove2.me/theorems/321dd907-6ebf-5f40-bc0b-306b4e73861f
-- title:
--   form B sq le: form B sq le
-- statement:
--   **Cauchy–Schwarz** for the Green form on test functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8341-L8348
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8341-L8348

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem formB_sq_le {p q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : formB p q ^ 2 ≤ formB p p * formB q q := by sorry
