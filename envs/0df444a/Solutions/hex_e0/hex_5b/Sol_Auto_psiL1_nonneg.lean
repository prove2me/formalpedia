-- Prove2me | solution 1 for Auto.psiL1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:30.015645+00:00
-- url     : https://prove2.me/submissions/53ac7bc7-9a69-4f18-b27e-3ff19bee7c79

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
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution : 0 ≤ psiL1 := ENNReal.toReal_nonneg
end Auto
