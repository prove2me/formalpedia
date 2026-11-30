-- Prove2me | Theorems.hex_04.hex_d5.Thm_GlobalTheory_SaturatedSublatticeComplement_main
-- name    : GlobalTheory.SaturatedSublatticeComplement.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:11.732572+00:00
-- url     : https://prove2.me/theorems/04d581cd-b25d-4ac0-ae38-dabc3b16700f
-- title:
--   Saturated Sublattice Complement: main
-- statement:
--   The Saturated Sublattice Complement construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SaturatedHasComplement.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SaturatedHasComplement.lean#L56-L60

import Mathlib
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedHasComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SaturatedSublatticeComplement
universe u_1 u_2
open Module

theorem GlobalTheory.SaturatedSublatticeComplement.main : ∀ {R : Type u_1} {V : Type u_2} [inst : CommRing R] [IsDedekindDomain R]
    [inst_2 : AddCommGroup V] [inst_3 : Module R V] (N M : Submodule R V), N ≤ M →
    Submodule.FG M → (∀ (r : R) (y : V), r ≠ (0 : R) → y ∈ M → r • y ∈ N → y ∈ N) →
    ∃ (A : Submodule R V), A ⊓ N = ⊥ ∧ A ⊔ N = M := by sorry
