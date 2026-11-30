-- Prove2me | Theorems.hex_06.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_coneQ_eq_061871bbf1ea
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_coneQ_eq_061871bbf1ea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:57.382608+00:00
-- url     : https://prove2.me/theorems/06c9b952-5271-5004-b5b0-5a6586e4b371
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span cone Q eq 061871bbf1ea: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span cone Q eq 061871bbf1ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span cone Q eq 061871bbf1ea construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span cone Q eq 061871bbf1ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L62-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L62-L80

import Mathlib
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.HilbFnValueSpan
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_coneQ_eq_061871bbf1ea (y : (Σ k, ι k) → Ω) {f : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) :
    coneQ y f = MvPolynomial.C (aeval y f) * ∏ k, MvPolynomial.X k ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbFnValueSpan».«coneQ_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_coneQ_eq_061871bbf1ea
