-- Prove2me | Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst
-- name    : SumsDifferences.CoupledEntropy.pushWeight_fst_eq_margFst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:03:45.794662+00:00
-- url     : https://prove2.me/theorems/0954a2e4-41bf-4a94-a846-4021231007eb
-- title:
--   Coupled Entropy: push Weight fst eq marg Fst
-- statement:
--   The Coupled Entropy construction uses the push Weight fst eq marg Fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L366-L370
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L366-L370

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

theorem SumsDifferences.CoupledEntropy.pushWeight_fst_eq_margFst (Γ : Finset (G × G)) (z : G) :
    pushWeight Γ (fun _ => (#Γ : ℝ)⁻¹) Prod.fst z = (margFst Γ).coeff z := by sorry
