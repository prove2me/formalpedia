-- Prove2me | Theorems.hex_41.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_mul_mem_chartLat_fe1276d53a3a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_mul_mem_chartLat_fe1276d53a3a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:09.51429+00:00
-- url     : https://prove2.me/theorems/41a5a7d2-777c-5db6-9d9b-a05e224c28d5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections mul mem chart Lat fe1276d53a3a: P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections mul mem chart Lat fe1276d53a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections mul mem chart Lat fe1276d53a3a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections mul mem chart Lat fe1276d53a3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L20-L33

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_9c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSectionsPower
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
import Definitions.hex_b5.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSections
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EuclideanSections
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_mul_mem_chartLat_fe1276d53a3a {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n j : ℕ} {s t : Ω} (hs : s ∈ chartLat y a n)
    (ht : t ∈ chartLat y a j) : s * t ∈ chartLat y a (n + j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EuclideanSections».«mul_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_mul_mem_chartLat_fe1276d53a3a
