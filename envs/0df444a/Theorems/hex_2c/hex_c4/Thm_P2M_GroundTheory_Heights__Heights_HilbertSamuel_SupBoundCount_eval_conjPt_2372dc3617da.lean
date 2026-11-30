-- Prove2me | Theorems.hex_2c.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_conjPt_2372dc3617da
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_conjPt_2372dc3617da
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:21.811747+00:00
-- url     : https://prove2.me/theorems/2cc40efa-7cb6-5a68-8977-862c274d6279
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count eval conj Pt 2372dc3617da: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count eval conj Pt 2372dc3617da
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count eval conj Pt 2372dc3617da construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count eval conj Pt 2372dc3617da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L79-L84

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_conjPt_2372dc3617da (f : MRing ι) (z : (Σ k, ι k) → ℂ) :
    eval (conjPt z) (map (Int.castRingHom ℂ) f) = starRingEnd ℂ (eval z (map (Int.castRingHom ℂ) f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«eval_conjPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_conjPt_2372dc3617da
