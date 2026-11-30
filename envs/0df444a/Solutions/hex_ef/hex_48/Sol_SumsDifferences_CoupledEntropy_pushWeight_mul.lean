-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushWeight_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:00:21.189216+00:00
-- url     : https://prove2.me/submissions/7a7db2ba-ecd6-41f5-9d95-59e0eb8a36b3

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_13.hex_c0.Thm_SumsDifferences_CoupledEntropy_pushWeight_support_id
public import Theorems.hex_60.hex_c8.Thm_SumsDifferences_CoupledEntropy_pushWeight_add_eq_mul

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (f g : AddMonoidAlgebra ℝ G) (z : G) :
    pushWeight (f.coeff.support ×ˢ g.coeff.support) (productLaw (⇑f.coeff) (⇑g.coeff))
      (fun ω => ω.1 + ω.2) z = (f * g).coeff z :=
  pushWeight_add_eq_mul (F₁ := id) (F₂ := id) (pushWeight_support_id f)
    (pushWeight_support_id g) z
end SumsDifferences.CoupledEntropy
