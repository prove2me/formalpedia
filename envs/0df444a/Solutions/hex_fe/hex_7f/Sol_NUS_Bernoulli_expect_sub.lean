-- Prove2me | solution 1 for NUS.Bernoulli.expect_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:29:49.007527+00:00
-- url     : https://prove2.me/submissions/6c2aa49d-5545-4e43-8561-96203e85d53a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (F G : (ι → Bool) → ℝ) :
    expect θ (fun ω => F ω - G ω) = expect θ F - expect θ G := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => mul_sub _ _ _
end NUS.Bernoulli
