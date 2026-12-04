-- Prove2me | Theorems.hex_2b.hex_d5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_approx_bound
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_approx_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:58.835773+00:00
-- url     : https://prove2.me/theorems/2bd57bd8-1e8f-5d04-befb-fe08ef36f0ff
-- title:
--   Cuspidal Spectrum: exists approx bound
-- statement:
--   The Cuspidal Spectrum construction uses the exists approx bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L67-L75

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
include μ

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_approx_bound (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : CompactlySupportedContinuousMap (normOneGL K n) ℂ,
      (∃ B : ℝ, ∀ φ ∈ cuspidalL2 μ, ∀ x, ‖rconv (rationalGLOne K n) μ f' φ x‖ ≤ B * ‖φ‖) ∧
        ∫ x, ‖g x - f' x‖ ∂μ ≤ ε := by sorry
