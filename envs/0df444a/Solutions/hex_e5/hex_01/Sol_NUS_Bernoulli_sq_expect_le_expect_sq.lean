-- Prove2me | solution 1 for NUS.Bernoulli.sq_expect_le_expect_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:28:11.428265+00:00
-- url     : https://prove2.me/submissions/27606b1e-faa7-4e9e-b541-3d66d4d28a0c

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_a0.hex_b1.Thm_NUS_Bernoulli_wt_nonneg
import Theorems.hex_c7.hex_88.Thm_NUS_Bernoulli_sum_wt
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (F : (ι → Bool) → ℝ) :
    (expect θ F) ^ 2 ≤ expect θ (fun ω => (F ω) ^ 2) := by
  unfold expect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → Bool))
    (fun ω => Real.sqrt (wt θ ω)) (fun ω => Real.sqrt (wt θ ω) * F ω)
  have hsqrt : ∀ ω : ι → Bool, (Real.sqrt (wt θ ω)) ^ 2 = wt θ ω := by
    intro ω
    exact Real.sq_sqrt (wt_nonneg hθ0 hθ1 ω)
  have hmul : ∀ ω : ι → Bool,
      Real.sqrt (wt θ ω) * Real.sqrt (wt θ ω) = wt θ ω := by
    intro ω
    exact Real.mul_self_sqrt (wt_nonneg hθ0 hθ1 ω)
  simpa only [← mul_assoc, hmul, hsqrt, one_mul, sum_wt, mul_one, mul_pow] using hcs
end NUS.Bernoulli
