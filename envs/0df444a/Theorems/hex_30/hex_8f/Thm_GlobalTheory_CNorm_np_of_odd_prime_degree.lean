-- Prove2me | Theorems.hex_30.hex_8f.Thm_GlobalTheory_CNorm_np_of_odd_prime_degree
-- name    : GlobalTheory.CNorm.np_of_odd_prime_degree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:51:43.151839+00:00
-- url     : https://prove2.me/theorems/308fed3c-e9cf-5090-a5a5-12a6cc93149b
-- title:
--   CNorm: np of odd prime degree
-- statement:
--   The CNorm construction uses the np of odd prime degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegree.lean#L42-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfOddPrimeDegree.lean#L42-L64

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPushoutPrimitiveRoot
import Definitions.hex_e8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankPrimeOfIsPrimitiveRoot
import Definitions.hex_ad.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangeProperties
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfOddPrimeDegree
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

theorem GlobalTheory.CNorm.np_of_odd_prime_degree : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [IsGalois F E],
    p.Prime → p ≠ 2 → Module.finrank F E = p → NP F E := by sorry
