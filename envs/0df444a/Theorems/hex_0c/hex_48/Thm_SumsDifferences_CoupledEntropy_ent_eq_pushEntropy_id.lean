-- Prove2me | Theorems.hex_0c.hex_48.Thm_SumsDifferences_CoupledEntropy_ent_eq_pushEntropy_id
-- name    : SumsDifferences.CoupledEntropy.ent_eq_pushEntropy_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:13:02.177994+00:00
-- url     : https://prove2.me/theorems/0c487095-8827-5ae5-81ca-20c973d6942f
-- title:
--   Coupled Entropy: ent eq push Entropy id
-- statement:
--   The Coupled Entropy construction uses the ent eq push Entropy id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L127-L129
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L127-L129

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

theorem SumsDifferences.CoupledEntropy.ent_eq_pushEntropy_id (f : AddMonoidAlgebra ℝ G) :
    ent f = pushEntropy f.coeff.support (⇑f.coeff) id := by sorry
