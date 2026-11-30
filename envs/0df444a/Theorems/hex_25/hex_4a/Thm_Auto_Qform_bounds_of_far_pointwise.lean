-- Prove2me | Theorems.hex_25.hex_4a.Thm_Auto_Qform_bounds_of_far_pointwise
-- name    : Auto.Qform_bounds_of_far_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:24:28.978985+00:00
-- url     : https://prove2.me/theorems/254a35ff-98ee-5a14-9dea-5dcae626f5fc
-- title:
--   Auto: Qform bounds of far pointwise
-- statement:
--   Pointwise form of **(3.8)**: between two caps whose centres are `d ≥ 11 w` apart the
--   form `-Q` is comparable to `d²`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L225-L257
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L225-L257

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace

theorem Auto.Qform_bounds_of_far_pointwise {w d r t u r' t' u' : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2)
    (hlo : d - w ≤ |t - t'|) (hhi : |t - t'| ≤ d + w) :
    (1 / 2) * d ^ 2 ≤ -Qform (Phi r t u - Phi r' t' u')
      ∧ -Qform (Phi r t u - Phi r' t' u') ≤ 5 * d ^ 2 := by sorry
