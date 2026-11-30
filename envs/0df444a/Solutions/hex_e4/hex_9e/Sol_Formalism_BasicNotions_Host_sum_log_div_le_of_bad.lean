-- Prove2me | solution 1 for Formalism.BasicNotions.Host.sum_log_div_le_of_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:27:02.083518+00:00
-- url     : https://prove2.me/submissions/a005dac0-54b5-4aaa-bc05-ea302927c824

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Theorems.hex_43.hex_ca.Thm_Formalism_BasicNotions_Host_sum_small_gt_log_div_le
import Theorems.hex_08.hex_53.Thm_Formalism_BasicNotions_Host_card_bad_sdiff_le
import Theorems.hex_6f.hex_9e.Thm_GlobalTheory_sum_log_div_sub_one_le_three_mul_log_add_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Host
theorem _root_.solution (B : ℕ) (S T : Finset ℕ) (hB : 3 ≤ B) (hS : S.card + 2 ≤ B) (hp : ∀ p ∈ T, p.Prime)
    (hT : ∀ p ∈ T, B < p → p ∈ Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S) :
    ∑ p ∈ T, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 + 4 * Real.log H.rdE / B := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun p => p ∈ H.small ∧ B < p)]
  have h1 := H.sum_small_gt_log_div_le (B := B) (by omega) (T.filter fun p => p ∈ H.small ∧ B < p)
    fun p h => (Finset.mem_filter.1 h).2
  have h2 := GlobalTheory.sum_log_div_sub_one_le_three_mul_log_add_one B (T.filter fun p => ¬ (p ∈ H.small ∧ B < p)) hB
    (fun p h => hp p (Finset.mem_filter.1 h).1) (by
      refine ((Finset.card_le_card fun p h => ?_).trans (H.card_bad_sdiff_le S)).trans hS
      obtain ⟨h, hb⟩ := Finset.mem_filter.1 h
      obtain ⟨h, hn⟩ := Finset.mem_filter.1 h
      exact Finset.mem_sdiff.2 ⟨hT p h hb, fun hs => hn ⟨hs, hb⟩⟩)
  linarith
end Formalism.BasicNotions.Host
