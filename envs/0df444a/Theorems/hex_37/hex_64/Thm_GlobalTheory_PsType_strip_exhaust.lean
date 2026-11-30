-- Prove2me | Theorems.hex_37.hex_64.Thm_GlobalTheory_PsType_strip_exhaust
-- name    : GlobalTheory.PsType.strip_exhaust
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:16.221826+00:00
-- url     : https://prove2.me/theorems/3764c426-bcb3-4090-8b73-c9d56aceb6a4
-- title:
--   Ps Type: strip exhaust
-- statement:
--   The Ps Type construction uses the strip exhaust property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripsExhaustParabolicUnipotentRadical.lean#L11-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripsExhaustParabolicUnipotentRadical.lean#L11-L63

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_91.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubsingletonJacquetIff
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.strip_exhaust : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (ϖ : k), (∀ i, IsSmoothChar (ψ i)) → ϖ ≠ 0 → valuation k ϖ < 1 →
    (∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ) →
    ∀ y ∈ unipRad k (two (stdSum (rfl : r + t = r + t))), ∃ m, y ∈ strip ψ r ϖ m := by sorry
