-- Prove2me | Theorems.hex_39.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_blockDeg_add_185c07efb8b2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_blockDeg_add_185c07efb8b2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:25.948072+00:00
-- url     : https://prove2.me/theorems/39756d66-1752-446a-8083-8f4318d8c4e6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese block Deg add 185c07efb8b2: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese block Deg add 185c07efb8b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese block Deg add 185c07efb8b2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese block Deg add 185c07efb8b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L100-L104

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
variable [DecidableEq K]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_blockDeg_add_185c07efb8b2 (n n' : ℕ) :
    (blockDeg (none : Option K) n + blockDeg (none : Option K) n' : Option K → ℕ) = blockDeg none (n + n') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«blockDeg_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_blockDeg_add_185c07efb8b2
