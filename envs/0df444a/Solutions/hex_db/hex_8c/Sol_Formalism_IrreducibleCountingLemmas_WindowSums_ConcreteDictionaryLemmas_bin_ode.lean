-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.bin_ode
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:54:06.610601+00:00
-- url     : https://prove2.me/submissions/4f238f08-adb4-4fb0-af1e-9b4620e78f91

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (c : ℤ_[l]) :
    (1 + X) * d⁄dX ℤ_[l] (binomialSeries ℤ_[l] c) = C c * binomialSeries ℤ_[l] c := by
  ext n
  have key : ∀ n : ℕ, ((n : ℤ_[l]) + 1) * Ring.choose c (n + 1) = Ring.choose c n * (c - n) := by
    intro n
    have := Ring.choose_smul_choose c (Nat.le_succ n)
    simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, add_tsub_cancel_left,
      Ring.choose_one_right, nsmul_eq_mul] at this
    push_cast at this
    exact this
  rw [add_mul, one_mul, map_add, coeff_derivative, coeff_C_mul]
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  cases n with
  | zero =>
    have := key 0
    simp only [coeff_zero_X_mul, add_zero]
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul] at this ⊢
    rw [mul_one, this, mul_comm]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
    have := key (m + 1)
    push_cast at this ⊢
    linear_combination this
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
