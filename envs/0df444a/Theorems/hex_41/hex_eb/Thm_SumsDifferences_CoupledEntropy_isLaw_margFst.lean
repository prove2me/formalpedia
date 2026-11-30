-- Prove2me | Theorems.hex_41.hex_eb.Thm_SumsDifferences_CoupledEntropy_isLaw_margFst
-- name    : SumsDifferences.CoupledEntropy.isLaw_margFst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:28:07.44535+00:00
-- url     : https://prove2.me/theorems/41eb6ce5-fc3d-5161-88c2-378cc7bba341
-- title:
--   Coupled Entropy: is Law marg Fst
-- statement:
--   The Coupled Entropy construction uses the is Law marg Fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L387-L388
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L387-L388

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

theorem SumsDifferences.CoupledEntropy.isLaw_margFst {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : IsLaw (margFst Γ) := by sorry
