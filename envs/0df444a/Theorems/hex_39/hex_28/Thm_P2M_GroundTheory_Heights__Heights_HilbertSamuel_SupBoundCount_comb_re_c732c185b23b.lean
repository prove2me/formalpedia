-- Prove2me | Theorems.hex_39.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_re_c732c185b23b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_re_c732c185b23b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:21.705759+00:00
-- url     : https://prove2.me/theorems/39283cd8-6316-4d92-8de2-43a672fbec1b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count comb re c732c185b23b: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count comb re c732c185b23b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count comb re c732c185b23b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count comb re c732c185b23b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L190-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L190-L192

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_re_c732c185b23b {r : ℕ} (f : Fin r → MRing ι) (a : Fin r → ℝ) (z : (Σ k, ι k) → ℂ) :
    (comb f a z).re = ∑ k, a k * (eval z (map (Int.castRingHom ℂ) (f k))).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«comb_re» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_comb_re_c732c185b23b
