-- Prove2me | Theorems.hex_38.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_pairRe_8958697722ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_pairRe_8958697722ca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:47.25204+00:00
-- url     : https://prove2.me/theorems/384f0163-e399-50eb-b074-0fff99ae1cd0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count quad pair Re 8958697722ca: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count quad pair Re 8958697722ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count quad pair Re 8958697722ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count quad pair Re 8958697722ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L198-L207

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_pairRe_8958697722ca (A : HermLine ι) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι) (a : Fin r → ℝ)
    (z : (Σ k, ι k) → ℂ) :
    ∑ k, a k * ∑ l, pairRe A n (f k) (f l) z * a l = ‖comb f a z‖ ^ 2 / A.h z ^ (2 * n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«quad_pairRe» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_quad_pairRe_8958697722ca
