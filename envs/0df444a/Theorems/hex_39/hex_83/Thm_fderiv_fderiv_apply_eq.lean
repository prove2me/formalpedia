-- Prove2me | Theorems.hex_39.hex_83.Thm_fderiv_fderiv_apply_eq
-- name    : fderiv_fderiv_apply_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:31.759124+00:00
-- url     : https://prove2.me/theorems/3983af16-e61e-51f3-83c1-c7d8c32ce3a0
-- title:
--   fderiv fderiv apply eq: fderiv fderiv apply eq
-- statement:
--   The fderiv fderiv apply eq construction uses the fderiv fderiv apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3604-L3609
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3604-L3609

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_fderiv_apply_eq {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (x v : ℂ) :
    fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by sorry
