-- Prove2me | Theorems.hex_23.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockMapC_conjPt_ad57bcb02243
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockMapC_conjPt_ad57bcb02243
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:36.849128+00:00
-- url     : https://prove2.me/theorems/237675af-7ade-561a-99a5-1faa082a5d90
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Map C conj Pt ad57bcb02243: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Map C conj Pt ad57bcb02243
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Map C conj Pt ad57bcb02243 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi block Map C conj Pt ad57bcb02243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L251-L254

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockMapC_conjPt_ad57bcb02243 (k₀ : K) {J : Type} [Fintype J] (M : Matrix J (ι k₀) ℤ) (z : (Σ k, ι k) → ℂ) :
    blockMapC k₀ M (conjPt z) = conjPt (blockMapC k₀ M z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«blockMapC_conjPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockMapC_conjPt_ad57bcb02243
