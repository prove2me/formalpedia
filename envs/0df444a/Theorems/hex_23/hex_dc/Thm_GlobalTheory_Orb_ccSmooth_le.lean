-- Prove2me | Theorems.hex_23.hex_dc.Thm_GlobalTheory_Orb_ccSmooth_le
-- name    : GlobalTheory.Orb.ccSmooth_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:22.392156+00:00
-- url     : https://prove2.me/theorems/23dc9e4d-4f8d-465f-a9cd-25443ea51650
-- title:
--   Orb: cc Smooth le
-- statement:
--   The Orb construction uses the cc Smooth le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L169-L172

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

theorem GlobalTheory.Orb.ccSmooth_le {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] {c' : H → X'} {p : X' → X}
    (hp : ContDiff ℝ ∞ p) (e : ∀ g, c g = p (c' g)) : CcSmooth c ≤ CcSmooth c' := by sorry
