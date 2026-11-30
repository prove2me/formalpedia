-- Prove2me | Theorems.hex_0c.hex_4c.Thm_GlobalTheory_TorsCount_card_primary
-- name    : GlobalTheory.TorsCount.card_primary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:34:18.348966+00:00
-- url     : https://prove2.me/theorems/0c4cd632-9554-57c9-a53c-e2f9ee2554d1
-- title:
--   Tors Count: card primary
-- statement:
--   The Tors Count construction uses the card primary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/CardPrimaryTorsionTuplesKilledByMatrix.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/CardPrimaryTorsionTuplesKilledByMatrix.lean#L11-L23

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructureStatement
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_a1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardPrimaryTorsionTuplesKilledByMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsCount

theorem GlobalTheory.TorsCount.card_primary (C : Type) [AddCommGroup C] [Finite C] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    Nat.card {c : C // ∃ j : ℕ, ℓ ^ j • c = 0} = ℓ ^ (Nat.card C).factorization ℓ := by sorry
