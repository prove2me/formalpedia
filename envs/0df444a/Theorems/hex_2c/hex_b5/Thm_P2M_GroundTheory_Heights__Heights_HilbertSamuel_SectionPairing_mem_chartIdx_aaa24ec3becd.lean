-- Prove2me | Theorems.hex_2c.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_mem_chartIdx_aaa24ec3becd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_mem_chartIdx_aaa24ec3becd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:13.844761+00:00
-- url     : https://prove2.me/theorems/2cb5c896-eec3-52a1-b89a-3b607d679ced
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing mem chart Idx aaa24ec3becd: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing mem chart Idx aaa24ec3becd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing mem chart Idx aaa24ec3becd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing mem chart Idx aaa24ec3becd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L20-L21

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_mem_chartIdx_aaa24ec3becd (x : X) : x ∈ (A.chart (chartIdx A x)).source := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«mem_chartIdx» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_mem_chartIdx_aaa24ec3becd
