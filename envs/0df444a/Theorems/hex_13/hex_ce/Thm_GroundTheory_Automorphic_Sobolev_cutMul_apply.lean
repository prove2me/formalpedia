-- Prove2me | Theorems.hex_13.hex_ce.Thm_GroundTheory_Automorphic_Sobolev_cutMul_apply
-- name    : GroundTheory.Automorphic.Sobolev.cutMul_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:26:28.092109+00:00
-- url     : https://prove2.me/theorems/13ce5041-3d39-52f1-8eaa-b6604b580453
-- title:
--   Sobolev: cut Mul apply
-- statement:
--   The Sobolev construction uses the cut Mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L53-L55

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.cutMul_apply {Ω : Set E} (hΩ : IsOpen Ω) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a Ω)
    (χ : 𝓢(E, ℂ)) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) (x : E) :
    cutMul hΩ ha χ hχc hχΩ x = χ x * a x := by sorry
