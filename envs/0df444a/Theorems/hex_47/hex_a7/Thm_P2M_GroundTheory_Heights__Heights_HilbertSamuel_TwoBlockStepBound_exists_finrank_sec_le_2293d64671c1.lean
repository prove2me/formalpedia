-- Prove2me | Theorems.hex_47.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:28.774617+00:00
-- url     : https://prove2.me/theorems/47a7d190-d233-5ade-998a-b5787c61eeac
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound exists finrank sec le 2293d64671c1: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound exists finrank sec l
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound exists finrank sec le 2293d64671c1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound exists finrank sec le 2293d64671c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L52-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L52-L81

import Mathlib
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_c7.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1 (hRank : RankOfSections.Statement) {x : Ix κ → Ω} {D : ℕ}
    (hX : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ, 1 ≤ m → (finrank ℤ (sec ℤ x m) : ℝ) ≤ R * (m : ℝ) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockStepBound».«exists_finrank_sec_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_exists_finrank_sec_le_2293d64671c1
