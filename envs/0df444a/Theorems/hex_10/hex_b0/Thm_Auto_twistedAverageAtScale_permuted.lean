-- Prove2me | Theorems.hex_10.hex_b0.Thm_Auto_twistedAverageAtScale_permuted
-- name    : Auto.twistedAverageAtScale_permuted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:46.418133+00:00
-- url     : https://prove2.me/theorems/10b0b1bc-23d4-53bf-b4d7-6d18ab0b18d5
-- title:
--   Auto: twisted Average At Scale permuted
-- statement:
--   The Auto construction uses the twisted Average At Scale permuted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2005-L2017
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2005-L2017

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

theorem Auto.twistedAverageAtScale_permuted {n : ℕ} (π : Equiv.Perm (Fin n))
    (t : ℝ) (χ : ℝ → ℝ) (f : Fin n → SchwartzMap (rteRealVector n) ℝ)
    (x : rteRealVector n) :
    Auto.rteTwistedAverageAtScale t χ
        (fun i y ↦ permutedSchwartz π f i y) (coordinatePerm π x) =
      Auto.rteTwistedAverageAtScale t χ (fun i y ↦ f i y) x := by sorry
