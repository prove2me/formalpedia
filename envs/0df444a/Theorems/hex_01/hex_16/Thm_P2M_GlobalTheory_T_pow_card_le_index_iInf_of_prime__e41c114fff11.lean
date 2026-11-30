-- Prove2me | Theorems.hex_01.hex_16.Thm_P2M_GlobalTheory_T_pow_card_le_index_iInf_of_prime__e41c114fff11
-- name    : P2M_GlobalTheory_T_pow_card_le_index_iInf_of_prime__e41c114fff11
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:31.528745+00:00
-- url     : https://prove2.me/theorems/0116cd94-55a2-46ac-9bd7-4dbbf263f785
-- title:
--   P2 M Global Theory T pow card le index i Inf of prime  e41c114fff11: P2 M Global Theory T pow card le index i Inf of prime  e41c114fff11
-- statement:
--   The P2 M Global Theory T pow card le index i Inf of prime  e41c114fff11 construction uses the P2 M Global Theory T pow card le index i Inf of prime  e41c114fff11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowCardLeIndexIInfOfPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowCardLeIndexIInfOfPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCardLeIndexIInfOfPrime
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_a2.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCardLeIndexIInfOfPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_pow_card_le_index_iInf_of_prime__e41c114fff11 : ∀ (p : ℕ) (G ι : Type) [CommGroup G] [Fintype ι] (K : ι → Subgroup G), p.Prime → (∀ (i : ι) (x : G), x ^ p ∈ K i) → (∀ i, ∃ x, x ∉ K i ∧ ∀ j, j ≠ i → x ∈ K j) → (⨅ i, K i).index ≠ 0 → p ^ Fintype.card ι ≤ (⨅ i, K i).index := by sorry

alias «GlobalTheory».«T».«pow_card_le_index_iInf_of_prime'» := P2M_GlobalTheory_T_pow_card_le_index_iInf_of_prime__e41c114fff11
