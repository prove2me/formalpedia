-- Prove2me | Theorems.hex_10.hex_4f.Thm_GlobalTheory_natAbs_discr_of_sq_eq_neg_prime
-- name    : GlobalTheory.natAbs_discr_of_sq_eq_neg_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:36.689617+00:00
-- url     : https://prove2.me/theorems/104f3b0c-c6cc-47f8-8259-4b2926da4a30
-- title:
--   Global Theory: nat Abs discr of sq eq neg prime
-- statement:
--   The Global Theory construction uses the nat Abs discr of sq eq neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L32-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L32-L104

import Mathlib
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
open GlobalTheory
open NumberField IntermediateField Polynomial

theorem GlobalTheory.natAbs_discr_of_sq_eq_neg_prime (K : Type*) [Field K] [NumberField K] (q : ℕ)
    (hq : q.Prime) (h4 : q % 4 = 3) (x : K) (hx : x ^ 2 = -(q : K))
    (hK : Module.finrank ℚ K = 2) : (NumberField.discr K).natAbs = q := by sorry
