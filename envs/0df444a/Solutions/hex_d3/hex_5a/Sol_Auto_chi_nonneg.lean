-- Prove2me | solution 1 for Auto.chi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:13:21.071147+00:00
-- url     : https://prove2.me/submissions/aa8488a1-df18-446f-8a16-0729328b114e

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

theorem solution (x : ℝ) : 0 ≤ chi x := by
  unfold chi
  exact Real.smoothTransition.nonneg _
