-- Prove2me | Theorems.hex_0d.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_conj_graphLine_7db8289b2338
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_conj_graphLine_7db8289b2338
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:07.732059+00:00
-- url     : https://prove2.me/theorems/0d8ada13-5085-5df7-927e-55d5d39361f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric conj graph Line 7db8289b2338: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric conj graph Line 7db8289b2338
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric conj graph Line 7db8289b2338 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric conj graph Line 7db8289b2338 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L522-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L522-L531

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_conj_graphLine_7db8289b2338 {S : ((Σ k, ι k) → ℂ) → ℝ}
    (hSp : ∀ x : (Σ k, ι k) → ℂ, (∀ k, ∃ i, x ⟨k, i⟩ ≠ 0) → 0 < S x)
    (hSt : ∀ (c : K → ℂ) (x : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → S (fun p => c p.1 * x p) = S x) {N : ℕ}
    (hSc : ∀ x : (Σ k, ι k) → ℂ, S (fun p => (starRingEnd ℂ) (x p)) = S x) :
    IsConjInvariantH (graphLine S hSp hSt N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«conj_graphLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_conj_graphLine_7db8289b2338
