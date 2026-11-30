-- Prove2me | Theorems.hex_22.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_isSemipositiveRel_of_linear_16535a0ea3d5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_isSemipositiveRel_of_linear_16535a0ea3d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:48.671009+00:00
-- url     : https://prove2.me/theorems/2200b9a2-0e7e-56d7-a3ff-2169e2c3443d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics is Semipositive Rel of linear 16535a0ea3d5: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics is Semipositiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics is Semipositive Rel of linear 16535a0ea3d5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Metrics is Semipositive Rel of linear 16535a0ea3d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageMetrics.lean#L37-L53

import Mathlib
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_dd.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageMetrics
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageMetrics

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_isSemipositiveRel_of_linear_16535a0ea3d5 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {F : Type}
    [Fintype F] (A : HermLine ι) (L : ((Σ k, ι k) → ℂ) →L[ℂ] (F → ℂ))
    (hA : A.h = fun z => (fsMetric F).ρ (L z)) (hL : ∀ z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → L z ≠ 0)
    (P0 P : Ideal (MRing ι)) : IsSemipositiveRel P0 P A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageMetrics».«isSemipositiveRel_of_linear» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageMetrics_isSemipositiveRel_of_linear_16535a0ea3d5
