-- Prove2me | Theorems.hex_43.hex_04.Thm_herglotz_normal_identity
-- name    : herglotz_normal_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:34.682654+00:00
-- url     : https://prove2.me/theorems/43049e1a-31c6-56fd-ad43-6d7d715d2912
-- title:
--   herglotz normal identity: herglotz normal identity
-- statement:
--   `i D u(z)(w) - D u(z)(-i w) = k w f₀(z)`: the combination of the tangential derivative and
--   the conormal derivative.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8998-L9005
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8998-L9005

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem herglotz_normal_identity (k : ℝ) (a : CircFun) (z w : ℂ) :
    I * fderiv ℝ (herglotzWave k a) z w - fderiv ℝ (herglotzWave k a) z (-I * w) =
      k * w * herglotzVec k a z 0 := by sorry
