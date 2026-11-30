-- Prove2me | solution 1 for Auto.jump_estimates_imply_variation_enorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:10:48.708135+00:00
-- url     : https://prove2.me/submissions/d607e3f5-b437-438b-8288-10a093bc6943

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
public import Theorems.hex_46.hex_90.Thm_Auto_jump_estimates_imply_variation
public import Theorems.hex_bf.hex_04.Thm_Auto_real_jump_estimate_of_enorm

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal D * ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / r0))) :
    naturalVariationSeminorm a r ≤ ENNReal.ofReal
      (2 ^ (1 - 1 / r0) * (r / (r - r0)) ^ (1 / r) * √D) := by
  exact jump_estimates_imply_variation a hr0 hD hr
    (real_jump_estimate_of_enorm a hD hjump)
end Auto
