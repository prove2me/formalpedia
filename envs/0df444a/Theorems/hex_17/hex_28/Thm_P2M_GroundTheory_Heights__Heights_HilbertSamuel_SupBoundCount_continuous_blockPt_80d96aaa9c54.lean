-- Prove2me | Theorems.hex_17.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:34:42.448521+00:00
-- url     : https://prove2.me/theorems/17281329-0917-585f-b05d-486c64de2067
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous block Pt 80d96aaa9c54: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous block Pt 80d96aaa9c54
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous block Pt 80d96aaa9c54 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count continuous block Pt 80d96aaa9c54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L33-L48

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54 {β : Type*} [TopologicalSpace β] (d : HSMBlockDatum D K ι Ω)
    {Φ : ((Σ k, ι k) → ℂ) → β} (hc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (hinv : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → Φ (fun p => c p.1 * z p) = Φ z) :
    Continuous fun x => Φ (blockPt d x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«continuous_blockPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_continuous_blockPt_80d96aaa9c54
