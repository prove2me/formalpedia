-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.IsLaw.nonneg_on
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:05:09.369926+00:00
-- url     : https://prove2.me/submissions/a247d3b6-ec20-4d07-ae20-20b57ebc1d52

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
namespace IsLaw
theorem _root_.solution {f : AddMonoidAlgebra ℝ G} (hf : IsLaw f) :
    ∀ x ∈ f.coeff.support, 0 ≤ f.coeff x := fun x _ => hf.1 x
end IsLaw
end SumsDifferences.CoupledEntropy
