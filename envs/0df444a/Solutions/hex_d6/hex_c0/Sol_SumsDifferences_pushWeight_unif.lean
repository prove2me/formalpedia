-- Prove2me | solution 1 for SumsDifferences.pushWeight_unif
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:16:15.626801+00:00
-- url     : https://prove2.me/submissions/dc4b0c7f-c13c-48e7-9650-19294768c65d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} (f : ι → α) (a : α) :
    pushWeight s (fun _ => (#s : ℝ)⁻¹) f a = (#(s.filter fun i => f i = a) : ℝ) / #s := by
  rw [pushWeight, Finset.sum_const, nsmul_eq_mul]
  ring
end SumsDifferences
