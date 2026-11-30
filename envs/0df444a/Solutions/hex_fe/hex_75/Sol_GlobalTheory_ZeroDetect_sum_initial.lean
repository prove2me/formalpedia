-- Prove2me | solution 1 for GlobalTheory.ZeroDetect.sum_initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:35:51.020125+00:00
-- url     : https://prove2.me/submissions/95d25380-1d55-4334-ab10-bb8a0474dd09

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory.ZeroDetect
namespace _root_.GlobalTheory.ZeroDetect
theorem _root_.solution (f : ℕ → ℂ) (D : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Ioc 0 D,
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ D), (moebius d : ℤ) : ℤ) : ℂ) * f n = f 1 := by
  have hsum : ∀ n, ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
    intro n
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  rw [Finset.sum_eq_single 1]
  · simp [Finset.filter_singleton, hD]
  · intro n hn hn1
    have hfil : n.divisors.filter (fun d => d ≤ D) = n.divisors := by
      apply Finset.filter_true_of_mem
      intro d hd
      exact (Nat.divisor_le hd).trans (Finset.mem_Ioc.1 hn).2
    rw [hfil, hsum, if_neg hn1]
    simp
  · intro h
    exact absurd (Finset.mem_Ioc.2 ⟨zero_lt_one, hD⟩) h
end _root_.GlobalTheory.ZeroDetect
end GlobalTheory.ZeroDetect
