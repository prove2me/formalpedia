-- Prove2me | solution 2 for Auto.chi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:43:55.719154+00:00
-- url     : https://prove2.me/submissions/39a9f4fe-2f3f-48fb-bab8-3e829170f107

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
namespace Auto
theorem _root_.solution (x : ℝ) : 0 ≤ chi x := Real.smoothTransition.nonneg _
end Auto
