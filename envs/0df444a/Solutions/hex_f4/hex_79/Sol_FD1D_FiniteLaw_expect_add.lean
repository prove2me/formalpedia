-- Prove2me | solution 1 for FD1D.FiniteLaw.expect_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:24:58.328104+00:00
-- url     : https://prove2.me/submissions/da2cd02f-25f8-4570-8743-609532c978a0

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.FiniteLaw
variable {α : Type*} [Fintype α]
namespace FD1D.FiniteLaw
theorem _root_.solution (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]
end FD1D.FiniteLaw
