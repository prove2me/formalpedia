-- Prove2me | Theorems.hex_0b.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_isOpen_blockNonzero_63d96f6433a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_isOpen_blockNonzero_63d96f6433a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:29.04112+00:00
-- url     : https://prove2.me/theorems/0b54f437-326c-5dd2-bf1e-9f032045d406
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound is Open block Nonzero 63d96f6433a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound is Open
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound is Open block Nonzero 63d96f6433a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Sup Bound is Open block Nonzero 63d96f6433a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionSupBound.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionSupBound.lean#L46-L49

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_71.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionSupBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionSupBound
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_isOpen_blockNonzero_63d96f6433a3 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionSupBound».«isOpen_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionSupBound_isOpen_blockNonzero_63d96f6433a3
