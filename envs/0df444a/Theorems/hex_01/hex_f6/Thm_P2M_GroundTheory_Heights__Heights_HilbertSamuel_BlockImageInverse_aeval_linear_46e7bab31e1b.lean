-- Prove2me | Theorems.hex_01.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_linear_46e7bab31e1b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_linear_46e7bab31e1b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:19:55.090135+00:00
-- url     : https://prove2.me/theorems/01f6ca60-6279-5cf7-b3b5-6cb3d06faee7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval linear 46e7bab31e1b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval linear 46e7bab31e1b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval linear 46e7bab31e1b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse aeval linear 46e7bab31e1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L219-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L219-L221

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_linear_46e7bab31e1b {σ α : Type*} [Fintype α] {S : Type*} [CommRing S] [Algebra ℤ S] (v : σ → S)
    (A : α → ℤ) (q : α → σ) : aeval v (∑ j, C (A j) * X (q j) : MvPolynomial σ ℤ) = ∑ j, (A j : S) * v (q j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«aeval_linear» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_aeval_linear_46e7bab31e1b
