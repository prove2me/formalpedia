-- Prove2me | Theorems.hex_2a.hex_6a.Thm_SumsDifferences_CoupledEntropy_ent_mul_le_log_card
-- name    : SumsDifferences.CoupledEntropy.ent_mul_le_log_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:56:37.628043+00:00
-- url     : https://prove2.me/theorems/2a6a456b-d2cf-47d1-a48e-41870f796e4b
-- title:
--   Coupled Entropy: ent mul le log card
-- statement:
--   The law of `X + Y` lives on `supp X + supp Y`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L346-L353
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L346-L353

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

theorem SumsDifferences.CoupledEntropy.ent_mul_le_log_card {f g : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (hg : IsLaw g)
    {X Y : Finset G} (hX : f.coeff.support ⊆ X) (hY : g.coeff.support ⊆ Y) :
    ent (f * g) ≤ Real.log #(X + Y) := by sorry
