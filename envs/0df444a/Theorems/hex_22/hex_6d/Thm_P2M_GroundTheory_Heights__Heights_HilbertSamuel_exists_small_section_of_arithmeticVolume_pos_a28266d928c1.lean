-- Prove2me | Theorems.hex_22.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_small_section_of_arithmeticVolume_pos_a28266d928c1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_small_section_of_arithmeticVolume_pos_a28266d928c1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:17.172133+00:00
-- url     : https://prove2.me/theorems/226d38be-0940-552b-a5e5-373b5a51d7de
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists small section of arithmetic Volume pos a28266d928c1: P2 M Ground Theory Heights  Heights Hilbert Samuel exists small section of arithmetic Vol
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists small section of arithmetic Volume pos a28266d928c1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists small section of arithmetic Volume pos a28266d928c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L68-L93

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_small_section_of_arithmeticVolume_pos_a28266d928c1 {Ω : Type} [Field Ω] {Pr : ℕ → Ω → Prop} {La : ℕ → AddSubgroup Ω}
    {D : ℕ} (h : 0 < arVolP Pr La 1 D) : ∃ n, 1 ≤ n ∧ ∃ s ∈ La n, s ≠ 0 ∧ Pr n s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_small_section_of_arithmeticVolume_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_small_section_of_arithmeticVolume_pos_a28266d928c1
