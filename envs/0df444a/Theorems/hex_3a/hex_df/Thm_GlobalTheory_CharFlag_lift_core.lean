-- Prove2me | Theorems.hex_3a.hex_df.Thm_GlobalTheory_CharFlag_lift_core
-- name    : GlobalTheory.CharFlag.lift_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:24:15.865718+00:00
-- url     : https://prove2.me/theorems/3adfb76e-cc23-4d65-97da-2054bbf4c315
-- title:
--   Char Flag: lift core
-- statement:
--   The Char Flag construction uses the lift core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L59-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L59-L97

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

theorem GlobalTheory.CharFlag.lift_core (π : Representation k Γ V) (S : Submodule k V) (hS : Stab π S) {t : ℕ} (ψ : Fin t → Γ →* kˣ)
    (h : HasCharFlag (quotRep π S hS) ψ) :
    ∃ (R : ℕ) (W : Fin (R + 1 + 1) → Submodule k V) (rs : Fin t → Fin R), W 0 = ⊥ ∧ W (Fin.succ 0) = S ∧
      W (Fin.last (R + 1)) = ⊤ ∧ Monotone W ∧ (∀ g j x, x ∈ W j → π g x ∈ W j) ∧ Function.Injective rs ∧
      ∀ s, ∃ x ∈ W (rs s).succ.succ, x ∉ W (rs s).succ.castSucc ∧
        W (rs s).succ.succ = W (rs s).succ.castSucc ⊔ Submodule.span k {x} ∧
        ∀ g, π g x - ((ψ s g : kˣ) : k) • x ∈ W (rs s).succ.castSucc := by sorry
