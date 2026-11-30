-- Prove2me | solution 1 for Auto.coordinatePerm_symm_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:11:06.47974+00:00
-- url     : https://prove2.me/submissions/98566a15-393d-4b86-9d89-93293cb0918e

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_71.hex_a5.Thm_Auto_coordinatePerm_symm_axis

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : rteRealVector n) (s : ℝ) (i : Fin n) :
    (coordinatePerm π).symm (coordinatePerm π x + s • coordinateAxis i) =
      x + s • coordinateAxis (π.symm i) := by
  rw [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, coordinatePerm_symm_axis]
end Auto
