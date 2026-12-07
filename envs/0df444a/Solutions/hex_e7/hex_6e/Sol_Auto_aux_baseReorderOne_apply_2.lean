-- Prove2me | solution 2 for Auto.aux_baseReorderOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:44.412828+00:00
-- url     : https://prove2.me/submissions/7f8f1d47-f070-4fcc-8a72-dd09e1af2960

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
theorem solution (n : ℕ)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    aux_baseReorderOne n p = (p.2, (p.1.1 0, p.1.2 0)) := by 
  rfl
