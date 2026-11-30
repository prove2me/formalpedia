-- Prove2me | Theorems.hex_26.hex_af.Thm_GlobalTheory_T_exists_pos_nat_smul_mem_of_spanning_numberField_lattice
-- name    : GlobalTheory.T.exists_pos_nat_smul_mem_of_spanning_numberField_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:20:37.638253+00:00
-- url     : https://prove2.me/theorems/26af12d7-8480-4993-bc63-dfae6399e5d8
-- title:
--   T: exists pos nat smul mem of spanning number Field lattice
-- statement:
--   The T construction uses the exists pos nat smul mem of spanning number Field lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfSpanningNumberFieldLatticeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfSpanningNumberFieldLatticeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLattice
import Mathlib
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pos_nat_smul_mem_of_spanning_numberField_lattice : ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E)), Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → ∀ v : Fin r → E, ∃ q : ℕ, 0 < q ∧ (q : E) • v ∈ Λ := by sorry
