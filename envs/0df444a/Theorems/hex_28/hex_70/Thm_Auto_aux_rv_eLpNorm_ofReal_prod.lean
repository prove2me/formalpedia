-- Prove2me | Theorems.hex_28.hex_70.Thm_Auto_aux_rv_eLpNorm_ofReal_prod
-- name    : Auto.aux_rv_eLpNorm_ofReal_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:29.673358+00:00
-- url     : https://prove2.me/theorems/2870479d-08f0-4bf7-9895-f02ff69bd366
-- title:
--   Auto: aux rv e Lp Norm of Real prod
-- statement:
--   The product of input norms is likewise unchanged by real-to-complex inclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4579-L4585
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4579-L4585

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

theorem Auto.aux_rv_eLpNorm_ofReal_prod {n : ℕ} (p : Fin n → ℝ≥0∞)
    (f : Fin n → rteRealVector n → ℝ) :
    (∏ i, eLpNorm (fun x ↦ (f i x : ℂ)) (p i) volume ^ 2) =
      ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by sorry
