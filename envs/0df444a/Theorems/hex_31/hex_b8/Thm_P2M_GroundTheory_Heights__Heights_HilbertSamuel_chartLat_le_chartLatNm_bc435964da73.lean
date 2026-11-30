-- Prove2me | Theorems.hex_31.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:27:07.34393+00:00
-- url     : https://prove2.me/theorems/31b88c50-2162-53bc-899e-fbaafbabdda5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat le chart Lat Nm bc435964da73: P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat le chart Lat Nm bc435964da73
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat le chart Lat Nm bc435964da73 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat le chart Lat Nm bc435964da73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountMonoLattice.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountMonoLattice.lean#L11-L17

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountMonoLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
    {Ω : Type*} [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) :
    chartLat y a τ ≤ chartLatNm y a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«chartLat_le_chartLatNm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_le_chartLatNm_bc435964da73
