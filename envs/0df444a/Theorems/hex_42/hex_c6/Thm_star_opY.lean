-- Prove2me | Theorems.hex_42.hex_c6.Thm_star_opY
-- name    : star_opY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:43:56.093022+00:00
-- url     : https://prove2.me/theorems/42c65221-1c78-5435-a4d7-b3063607413b
-- title:
--   star op Y: star op Y
-- statement:
--   `Y` is skew-adjoint.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L180-L193
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L180-L193

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem star_opY (k : ℝ) : star (opY k) = -opY k := by sorry
