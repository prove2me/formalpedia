-- Prove2me | Theorems.hex_0a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:19:55.069174+00:00
-- url     : https://prove2.me/theorems/0ad9e40a-7b77-5e7c-bb0e-434b50d0c620
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval map Q a39759555329: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval map Q a39759555329
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval map Q a39759555329 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Chi aeval map Q a39759555329 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean#L127-L130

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329 {J : Type} (v : J → Ω) (f : MvPolynomial J ℤ) :
    aeval v (map (Int.castRingHom ℚ) f) = aeval v f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageChi».«aeval_mapQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_aeval_mapQ_a39759555329
