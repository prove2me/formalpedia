-- Prove2me | Theorems.hex_1a.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:40.212218+00:00
-- url     : https://prove2.me/theorems/1abc89ae-b6bc-4d40-a37d-809ad0d03658
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq continuous a4e05b17c451: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq continuous a4e05b17
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq continuous a4e05b17c451 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq continuous a4e05b17c451 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L92-L96

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451 (W : Weight L) (n : ℕ) {s : Fin A.n → X → ℂ}
    (hs : s ∈ L.sections n) : Continuous (ptNormSq W n s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«ptNormSq_continuous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451
