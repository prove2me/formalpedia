-- Prove2me | solution 1 for Auto.aux_baseReorderOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:17:10.669768+00:00
-- url     : https://prove2.me/submissions/148ac033-fa88-45bf-bdbf-b198894a0977

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    aux_baseReorderOne n p = (p.2, (p.1.1 0, p.1.2 0)) := by
  rfl
end Auto
