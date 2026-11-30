-- Prove2me | Theorems.hex_1d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:00.018109+00:00
-- url     : https://prove2.me/theorems/1dce7dc9-fa25-5331-a390-7632d2f15422
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese chart Lat mul 18b8e6f02236: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese chart Lat mul 18b8e6f02236
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese chart Lat mul 18b8e6f02236 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese chart Lat mul 18b8e6f02236 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L17-L33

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n m : ℕ} {s t : Ω} (hs : s ∈ chartLat y a n)
    (ht : t ∈ chartLat y a m) : s * t ∈ chartLat y a (n + m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«chartLat_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236
