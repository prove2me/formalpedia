-- Prove2me | solution 1 for GlobalTheory.T.exists_harrisTaylorDatum_at_prime_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:58.711754+00:00
-- url     : https://prove2.me/submissions/4a0f6123-639a-485c-8732-b116baec9629

import Mathlib
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHarrisTaylorDatumAtPrimeCoprime
import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHarrisTaylorDatumAtPrimeCoprimeStatement
import Theorems.hex_79.hex_07.Thm_GlobalTheory_GoodPrime_exists_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : GDatum) (N : ℕ), 0 < N → ∃ (p : ℕ) (_ : Fact p.Prime) (D : Datum p), N.Coprime p ∧ D.toG = G := by
  first | (exact @GlobalTheory.GoodPrime.exists_datum) | (exact GlobalTheory.GoodPrime.exists_datum) | (intros; apply GlobalTheory.GoodPrime.exists_datum  <;> assumption)
end _root_.GlobalTheory.T
