-- Prove2me | solution 1 for SumsDifferences.pushEntropy_unif_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:53.79848+00:00
-- url     : https://prove2.me/submissions/b33fa4c5-a3cc-46b9-bb2d-f09053d8456d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Theorems.hex_d6.hex_c0.Thm_SumsDifferences_pushWeight_unif

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} (f : ι → α) :
    pushEntropy s (fun _ => (#s : ℝ)⁻¹) f
      = ∑ a ∈ s.image f, Real.negMulLog ((#(s.filter fun i => f i = a) : ℝ) / #s) := by
  rw [pushEntropy, entropy]
  exact Finset.sum_congr rfl fun a _ => by rw [pushWeight_unif]
end SumsDifferences
