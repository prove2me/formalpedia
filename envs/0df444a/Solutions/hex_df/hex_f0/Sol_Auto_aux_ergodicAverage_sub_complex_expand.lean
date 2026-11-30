-- Prove2me | solution 1 for Auto.aux_ergodicAverage_sub_complex_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:15:51.219131+00:00
-- url     : https://prove2.me/submissions/8429df2b-40ff-42df-a925-d6865d2b9b80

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
public import Theorems.hex_36.hex_e3.Thm_Auto_aux_ergodicAverage_complex_expand

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N M : ℕ) (f : Fin n → X → ℂ) (x : X) :
    ergodicAverage S N f x - ergodicAverage S M f x =
      ∑ ε : Fin n → Fin 2, aux_complexComponentPhase ε *
        ((aux_realErgodicAverage S N (complexComponent ε f) x -
          aux_realErgodicAverage S M (complexComponent ε f) x : ℝ) : ℂ) := by
  rw [aux_ergodicAverage_complex_expand, aux_ergodicAverage_complex_expand]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  push_cast
  ring
end Auto
