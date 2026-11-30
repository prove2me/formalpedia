-- Prove2me | solution 1 for Auto.aux_jumpGrowth_as_variation_growth
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T02:13:12.897134+00:00
-- url     : https://prove2.me/submissions/d370b78c-4879-4145-b7a9-a47b546274fc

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

theorem solution (n J : ℕ) :
    jumpGrowth n J =
      (J : ℝ) ^ (1 - 2 / (2 : ℝ) ^ ((n : ℝ) - 1)) := by
  unfold jumpGrowth
  congr 2
  have hexp : -(n : ℝ) + 2 = 1 - ((n : ℝ) - 1) := by ring
  rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
