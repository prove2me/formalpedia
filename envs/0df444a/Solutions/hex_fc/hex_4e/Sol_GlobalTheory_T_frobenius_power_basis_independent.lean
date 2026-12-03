-- Prove2me | solution 1 for GlobalTheory.T.frobenius_power_basis_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:12.29267+00:00
-- url     : https://prove2.me/submissions/fb044a98-ef8e-4550-afa5-10f612946a95

import Mathlib
import Definitions.hex_cb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerBasisIndependent
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_54.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerBasisIndependentStatement
import Theorems.hex_05.hex_32.Thm_GlobalTheory_laurent_pow_indep_over_prime_pow_powers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ℕ → LaurentSeries (ZMod p)), ∑ i ∈ Finset.range (p ^ n), c i ^ (p ^ n) * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ i = 0 → ∀ i < p ^ n, c i = 0 := by
  first | exact @GlobalTheory.laurent_pow_indep_over_prime_pow_powers | exact GlobalTheory.laurent_pow_indep_over_prime_pow_powers | (intros; apply GlobalTheory.laurent_pow_indep_over_prime_pow_powers <;> assumption)
end _root_.GlobalTheory.T
