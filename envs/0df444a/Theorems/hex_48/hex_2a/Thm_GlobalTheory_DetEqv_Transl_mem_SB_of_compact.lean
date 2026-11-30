-- Prove2me | Theorems.hex_48.hex_2a.Thm_GlobalTheory_DetEqv_Transl_mem_SB_of_compact
-- name    : GlobalTheory.DetEqv.Transl.mem_SB_of_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:19.767019+00:00
-- url     : https://prove2.me/theorems/482a427b-d403-5909-9d8c-bade80720e84
-- title:
--   Transl: mem SB of compact
-- statement:
--   The Transl construction uses the mem SB of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfFiberIntegral.lean#L13-L24

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl

theorem GlobalTheory.DetEqv.Transl.mem_SB_of_compact {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : IsLocallyConstant f) {K : Set X}
    (hK : IsCompact K) (h : ∀ x ∉ K, f x = 0) : f ∈ SB X := by sorry
