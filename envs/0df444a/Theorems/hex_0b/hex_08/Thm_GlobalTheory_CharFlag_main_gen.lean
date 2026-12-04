-- Prove2me | Theorems.hex_0b.hex_08.Thm_GlobalTheory_CharFlag_main_gen
-- name    : GlobalTheory.CharFlag.main_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:39.149343+00:00
-- url     : https://prove2.me/theorems/0b085666-1719-540d-a5fc-623277a6f57f
-- title:
--   Char Flag: main gen
-- statement:
--   The Char Flag construction uses the main gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L242-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L242-L308

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]

theorem GlobalTheory.CharFlag.main_gen : ∀ (d : ℕ) {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    Module.finrank k V = d → ∀ (π : Representation k Γ V) {t : ℕ} (ψ : Fin t → Γ →* kˣ) {A : Type}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A] (α : Representation k Γ A),
    (∀ g, LinearMap.charpoly (π g) = LinearMap.charpoly (α g) * ∏ s, (X - C ((ψ s g : kˣ) : k))) →
    HasCharFlag π ψ := by sorry
