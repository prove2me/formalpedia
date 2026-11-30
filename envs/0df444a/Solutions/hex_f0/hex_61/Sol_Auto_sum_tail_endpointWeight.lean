-- Prove2me | solution 1 for Auto.sum_tail_endpointWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:04:54.949632+00:00
-- url     : https://prove2.me/submissions/028ee074-2080-4bc0-b8a1-f65ccf68caef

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
public import Theorems.hex_7a.hex_81.Thm_Auto_sum_tailOf
public import Theorems.hex_c6.hex_3a.Thm_Auto_endpointWeight_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (I : Finset (Fin (m + 2))) :
    ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 1) i =
      ∑ i ∈ I.erase 0, endpointWeight (m + 2) i := by
  calc
    ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 1) i =
        ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 2) i.succ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [endpointWeight_succ]
    _ = ∑ i ∈ I.erase 0, endpointWeight (m + 2) i :=
      sum_tailOf (m + 1) I (endpointWeight (m + 2))
end Auto
