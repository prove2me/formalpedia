-- Prove2me | Theorems.hex_3e.hex_81.Thm_GlobalTheory_AbhyankarRootUnit_mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow
-- name    : GlobalTheory.AbhyankarRootUnit.mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:51.112417+00:00
-- url     : https://prove2.me/theorems/3e819e61-7f57-45ee-8924-4f6e850fd400
-- title:
--   Abhyankar Root Unit: mem maximal Ideal and mem non Zero Divisors of pow
-- statement:
--   The Abhyankar Root Unit construction uses the mem maximal Ideal and mem non Zero Divisors of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarRootMemMaximalIdealNonZeroDivisors.lean#L29-L69

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarRootUnit
open scoped TensorProduct

theorem GlobalTheory.AbhyankarRootUnit.mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow (S L : Type) [CommRing S] [Field L]
    [Algebra S L] (π : S) (hπL : algebraMap S L π ≠ 0) (e : ℕ) (he : 0 < e) (D : Type)
    [CommRing D] [IsLocalRing D] [Algebra S D] (t : D) (ht : t ^ e = algebraMap S D π)
    (htu : ¬ IsUnit t) (Q : Ideal (integralClosure D (D ⊗[S] L))) [Q.IsMaximal] :
    algebraMap D (Localization.AtPrime Q) t ∈ maximalIdeal (Localization.AtPrime Q) ∧
      algebraMap D (Localization.AtPrime Q) t ∈ nonZeroDivisors (Localization.AtPrime Q) := by sorry
