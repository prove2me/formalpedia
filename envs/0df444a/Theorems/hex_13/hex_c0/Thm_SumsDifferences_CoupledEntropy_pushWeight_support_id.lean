-- Prove2me | Theorems.hex_13.hex_c0.Thm_SumsDifferences_CoupledEntropy_pushWeight_support_id
-- name    : SumsDifferences.CoupledEntropy.pushWeight_support_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:25:25.789512+00:00
-- url     : https://prove2.me/theorems/13c097ff-bff6-4a19-8849-49fcff134b39
-- title:
--   Coupled Entropy: push Weight support id
-- statement:
--   The identity random variable on the support of a law has the law itself.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L115-L124
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L115-L124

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
omit [AddCommGroup G]

theorem SumsDifferences.CoupledEntropy.pushWeight_support_id (f : AddMonoidAlgebra ℝ G) (z : G) :
    pushWeight f.coeff.support (⇑f.coeff) id z = f.coeff z := by sorry
