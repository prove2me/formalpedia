-- Prove2me | Theorems.hex_48.hex_bf.Thm_GlobalTheory_CNorm_pow_card_le_index_iInf_of_prime
-- name    : GlobalTheory.CNorm.pow_card_le_index_iInf_of_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:03.593825+00:00
-- url     : https://prove2.me/theorems/48bf0600-23b2-47ab-a080-994e7ada2f61
-- title:
--   CNorm: pow card le index i Inf of prime
-- statement:
--   The CNorm construction uses the pow card le index i Inf of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowCardLeIndexIInfOfPrime.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PowCardLeIndexIInfOfPrime.lean#L8-L51

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_1e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCardLeIndexIInfOfPrime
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
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.pow_card_le_index_iInf_of_prime :
    ∀ (p : ℕ) (G ι : Type) [CommGroup G] [Fintype ι] (K : ι → Subgroup G), p.Prime →
      (∀ (i : ι) (x : G), x ^ p ∈ K i) → (∀ i, ∃ x, x ∉ K i ∧ ∀ j, j ≠ i → x ∈ K j) →
      (⨅ i, K i).index ≠ 0 → p ^ Fintype.card ι ≤ (⨅ i, K i).index := by sorry
