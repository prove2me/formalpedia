-- Prove2me | Theorems.hex_20.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:59.612132+00:00
-- url     : https://prove2.me/theorems/2002981d-7361-58c7-ae8d-ed97c4ce54ac
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese mul monomial mem a45e68cc94e3: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese mul monomial mem a45e68cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese mul monomial mem a45e68cc94e3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese mul monomial mem a45e68cc94e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L66-L71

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {q : ℕ} {w : Fin q → Ω} {n : ℕ} {s : Ω}
    (hs : s ∈ chartLat y a n) (hw : ∀ j, w j ∈ chartLat y a 1) (μ : Fin q → ℕ) :
    s * ∏ j, w j ^ μ j ∈ chartLat y a (n + ∑ j, μ j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«mul_monomial_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
