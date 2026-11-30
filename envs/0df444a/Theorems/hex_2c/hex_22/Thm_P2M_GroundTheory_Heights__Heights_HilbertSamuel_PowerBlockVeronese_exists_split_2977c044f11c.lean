-- Prove2me | Theorems.hex_2c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_exists_split_2977c044f11c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_exists_split_2977c044f11c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:58.601148+00:00
-- url     : https://prove2.me/theorems/2c22d032-7b56-55b7-8387-a05e1a9ee95d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese exists split 2977c044f11c: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese exists split 2977c044f11c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese exists split 2977c044f11c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese exists split 2977c044f11c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L73-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L73-L94

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_exists_split_2977c044f11c {q : ℕ} (μ : Fin q → ℕ) :
    ∀ m : ℕ, m ≤ ∑ j, μ j → ∃ ν ν' : Fin q → ℕ, μ = ν + ν' ∧ ∑ j, ν j = m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«exists_split» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_exists_split_2977c044f11c
