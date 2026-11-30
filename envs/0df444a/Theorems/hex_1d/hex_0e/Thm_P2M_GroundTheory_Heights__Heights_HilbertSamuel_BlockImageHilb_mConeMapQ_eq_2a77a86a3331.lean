-- Prove2me | Theorems.hex_1d.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_mConeMapQ_eq_2a77a86a3331
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_mConeMapQ_eq_2a77a86a3331
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:06.559264+00:00
-- url     : https://prove2.me/theorems/1d0ee8a3-ef95-4a8e-b468-332751092235
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb m Cone Map Q eq 2a77a86a3331: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb m Cone Map Q eq 2a77a86a3331
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb m Cone Map Q eq 2a77a86a3331 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb m Cone Map Q eq 2a77a86a3331 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L75-L90

import Mathlib
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageHilb
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_mConeMapQ_eq_2a77a86a3331 (y : (Σ k, ι k) → Ω) {f : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) :
    mConeMapQ y f = MvPolynomial.C (aeval y f) * ∏ k, MvPolynomial.X k ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageHilb».«mConeMapQ_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_mConeMapQ_eq_2a77a86a3331
