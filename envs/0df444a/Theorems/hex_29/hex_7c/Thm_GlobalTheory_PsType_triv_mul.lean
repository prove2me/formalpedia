-- Prove2me | Theorems.hex_29.hex_7c.Thm_GlobalTheory_PsType_triv_mul
-- name    : GlobalTheory.PsType.triv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:18.548916+00:00
-- url     : https://prove2.me/theorems/297c3f16-10fa-4eb4-aa67-3ed8d31e34a8
-- title:
--   Ps Type: triv mul
-- statement:
--   The Ps Type construction uses the triv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L31-L33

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

theorem GlobalTheory.PsType.triv_mul (χ η : kˣ →* ℂˣ) (x : k) (h1 : Triv χ x) (h2 : Triv η x) : Triv (χ * η) x := by sorry
