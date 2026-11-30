-- Prove2me | Theorems.hex_07.hex_f0.Thm_GlobalTheory_Orb_exists_bump
-- name    : GlobalTheory.Orb.exists_bump
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:14:36.325804+00:00
-- url     : https://prove2.me/theorems/07f053ff-cdb8-5718-8f88-34a6ec9092af
-- title:
--   Orb: exists bump
-- statement:
--   The Orb construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L174-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L174-L184

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H X : Type*} [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {c : H → X} {f : H → ℂ}

theorem GlobalTheory.Orb.exists_bump [LocallyCompactSpace H] [T2Space H] [FiniteDimensional ℝ X] (hc : Topology.IsInducing c) {g : H}
    {U : Set H} (hU : U ∈ 𝓝 g) : ∃ φ : H → ℝ, (fun x => (φ x : ℂ)) ∈ CcSmooth c ∧ φ g = 1 ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      tsupport φ ⊆ U := by sorry
