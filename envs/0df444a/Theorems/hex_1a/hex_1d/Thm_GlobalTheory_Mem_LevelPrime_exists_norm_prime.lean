-- Prove2me | Theorems.hex_1a.hex_1d.Thm_GlobalTheory_Mem_LevelPrime_exists_norm_prime
-- name    : GlobalTheory.Mem.LevelPrime.exists_norm_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:20.977551+00:00
-- url     : https://prove2.me/theorems/1a1dbce6-f16e-593e-a523-d71020be9e12
-- title:
--   Level Prime: exists norm prime
-- statement:
--   The Level Prime construction uses the exists norm prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormPrime.lean#L149-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormPrime.lean#L149-L190

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_0c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitelyManyPrimesInRayClass
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_fb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormPrime
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevelPrime
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
variable {R : Ranks}

theorem GlobalTheory.Mem.LevelPrime.exists_norm_prime : ∀ (R : Ranks) (H : Host R) (M a N : ℕ), M ≠ 0 → Nat.Coprime a M →
    ∃ (π : 𝓞 H.E) (p : ℕ), p.Prime ∧ N < p ∧ (π : H.E) ∈ H.K ∧
      (π : H.E) * H.conj (π : H.E) = (p : H.E) ∧ π - (a : 𝓞 H.E) ∈ Ideal.span {(M : 𝓞 H.E)} ∧
      p ≡ a ^ 2 [MOD M] := by sorry
