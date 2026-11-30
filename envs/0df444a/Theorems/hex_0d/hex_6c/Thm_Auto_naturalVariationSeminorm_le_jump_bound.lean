-- Prove2me | Theorems.hex_0d.hex_6c.Thm_Auto_naturalVariationSeminorm_le_jump_bound
-- name    : Auto.naturalVariationSeminorm_le_jump_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:03.832934+00:00
-- url     : https://prove2.me/theorems/0d6c4df9-03b6-5a3a-8fac-60d33a7bc624
-- title:
--   Auto: natural Variation Seminorm le jump bound
-- statement:
--   The Auto construction uses the natural Variation Seminorm le jump bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L981-L997
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L981-L997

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

theorem Auto.naturalVariationSeminorm_le_jump_bound {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0)) :
    naturalVariationSeminorm a r ≤
      (ENNReal.ofReal ((2 ^ (1 - 1 / r0) * √D) ^ r * (r / (r - r0)))) ^ r⁻¹ := by sorry
