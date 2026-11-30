-- Prove2me | Theorems.hex_0a.hex_fb.Thm_GlobalTheory_setLIntegral_subgroup_eq_tsum
-- name    : GlobalTheory.setLIntegral_subgroup_eq_tsum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:49:28.182963+00:00
-- url     : https://prove2.me/theorems/0afb89e9-a6ef-4ee5-a194-8b99fdbe567a
-- title:
--   Global Theory: set LIntegral subgroup eq tsum
-- statement:
--   The Global Theory construction uses the set LIntegral subgroup eq tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EncardSmulMemLeEncardSmulInterNonempty.lean#L218-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EncardSmulMemLeEncardSmulInterNonempty.lean#L218-L226

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Pointwise
open GlobalTheory
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}
  [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [Countable G] {D D' : Set X}
  {K : Subgroup G}

theorem GlobalTheory.setLIntegral_subgroup_eq_tsum (hD : IsFundamentalDomain G D μ)
    (hD' : IsFundamentalDomain K D' μ) {u : X → ℝ≥0∞}
    (hu : ∀ (g : G) (x : X), u (g • x) = u x) :
    ∫⁻ x in D', u x ∂μ = ∑' _ : G ⧸ K, ∫⁻ x in D, u x ∂μ := by sorry
