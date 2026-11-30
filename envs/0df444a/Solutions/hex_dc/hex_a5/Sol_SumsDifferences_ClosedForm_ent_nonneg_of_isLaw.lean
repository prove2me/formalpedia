-- Prove2me | solution 1 for SumsDifferences.ClosedForm.ent_nonneg_of_isLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:13.115863+00:00
-- url     : https://prove2.me/submissions/6c21d0f7-7c56-4a53-ae44-1e41708a154c

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.ClosedForm
theorem _root_.solution {f : AddMonoidAlgebra ℝ G} (hf : IsLaw f) : 0 ≤ ent f := by
  unfold ent entropy
  refine Finset.sum_nonneg fun x hx => Real.negMulLog_nonneg (hf.1 x) ?_
  rw [← hf.2]
  exact Finset.single_le_sum (fun y _ => hf.1 y) hx
end SumsDifferences.ClosedForm
