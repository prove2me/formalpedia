-- Prove2me | Theorems.hex_2a.hex_b2.Thm_GlobalTheory_PsType_triv_isOpen_isClosed
-- name    : GlobalTheory.PsType.triv_isOpen_isClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:37.75396+00:00
-- url     : https://prove2.me/theorems/2ab273e8-6eee-492c-ba0e-926877d7020f
-- title:
--   Ps Type: triv is Open is Closed
-- statement:
--   The Ps Type construction uses the triv is Open is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L59-L63

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PsType.triv_isOpen_isClosed (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    IsOpen {x : k | Triv χ x} ∧ IsClosed {x : k | Triv χ x} := by sorry
