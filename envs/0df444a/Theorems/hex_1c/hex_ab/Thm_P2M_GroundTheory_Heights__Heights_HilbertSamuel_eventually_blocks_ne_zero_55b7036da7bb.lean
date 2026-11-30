-- Prove2me | Theorems.hex_1c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_blocks_ne_zero_55b7036da7bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_blocks_ne_zero_55b7036da7bb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:54:12.594132+00:00
-- url     : https://prove2.me/theorems/1cabb1d2-49da-5de5-ad8e-b6913bfbabf6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel eventually blocks ne zero 55b7036da7bb: P2 M Ground Theory Heights  Heights Hilbert Samuel eventually blocks ne zero 55b7036da7bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel eventually blocks ne zero 55b7036da7bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel eventually blocks ne zero 55b7036da7bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EventuallyBlocksNeZero.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EventuallyBlocksNeZero.lean#L13-L18

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_76.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EventuallyBlocksNeZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_blocks_ne_zero_55b7036da7bb {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ∀ᶠ w in 𝓝 z, ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«eventually_blocks_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_blocks_ne_zero_55b7036da7bb
