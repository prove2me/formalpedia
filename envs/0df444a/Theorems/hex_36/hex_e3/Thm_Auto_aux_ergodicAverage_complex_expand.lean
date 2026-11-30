-- Prove2me | Theorems.hex_36.hex_e3.Thm_Auto_aux_ergodicAverage_complex_expand
-- name    : Auto.aux_ergodicAverage_complex_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:14.211667+00:00
-- url     : https://prove2.me/theorems/36e386c1-41db-496c-ac94-39cca41b7feb
-- title:
--   Auto: aux ergodic Average complex expand
-- statement:
--   The finite real/imaginary expansion of a multiple ergodic average.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2423-L2442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2423-L2442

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
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_ergodicAverage_complex_expand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : ℕ) (f : Fin n → X → ℂ) (x : X) :
    ergodicAverage S N f x =
      ∑ ε : Fin n → Fin 2, aux_complexComponentPhase ε *
        (aux_realErgodicAverage S N (complexComponent ε f) x : ℂ) := by sorry
