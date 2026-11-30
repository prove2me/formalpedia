-- Prove2me | Theorems.hex_17.hex_94.Thm_Auto_aux_nCT_main_twisted_theorem
-- name    : Auto.aux_nCT_main_twisted_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:24.148359+00:00
-- url     : https://prove2.me/theorems/17940882-54d4-5fb6-bfe4-11dbe6723bf8
-- title:
--   Auto: aux n CT main twisted theorem
-- statement:
--   The Auto construction uses the aux n CT main twisted theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L174-L203
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L174-L203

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

theorem Auto.aux_nCT_main_twisted_theorem {n : ℕ} (hn : 2 ≤ n) {J : ℕ}
    {t : Fin (J + 1) → ℝ} (ht : ∀ i, 0 < t i)
    (ht' : StrictMono t)
    {f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ}
    (hf : ∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ min n (i.val + 2)) volume = 1) :
    ∑ j : Fin J, eLpNorm
        (fun x ↦ nCT.rescaledTwistedAverage (t j.succ)
            ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
            (fun i x ↦ f i x) x -
          nCT.rescaledTwistedAverage (t j.castSucc)
            ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
            (fun i x ↦ f i x) x)
        2 volume ^ 2 ≤
      (2 : ℝ≥0∞) ^ 666 * (J : ℝ≥0∞) ^
        (1 - (2 : ℝ) ^ (-(n : ℝ) + 2)) := by sorry
