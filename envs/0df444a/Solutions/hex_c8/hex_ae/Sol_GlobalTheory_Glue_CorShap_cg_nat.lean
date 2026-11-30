-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.cg_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:39.651214+00:00
-- url     : https://prove2.me/submissions/7bbdc18c-0c01-4056-bdc3-530efa9b07d7

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_3f.hex_49.Thm_GlobalTheory_Glue_CorShap_nat_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution {a b : ℕ} (h : (a : ZMod (l ^ n)) = b) : CgA A l n (a : Ω) (b : Ω) := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  refine ⟨((a / l ^ n : ℕ) : Ω) - ((b / l ^ n : ℕ) : Ω), sub_mem (nat_mem _) (nat_mem _), ?_⟩
  have e1 : (a : Ω) = ((a % l ^ n : ℕ) : Ω) + (l : Ω) ^ n * ((a / l ^ n : ℕ) : Ω) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  have e2 : (b : Ω) = ((b % l ^ n : ℕ) : Ω) + (l : Ω) ^ n * ((b / l ^ n : ℕ) : Ω) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  rw [e1, e2, h]; ring
end GlobalTheory.Glue.CorShap
