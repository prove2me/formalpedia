-- Prove2me | Theorems.hex_0a.hex_7b.Thm_SumsDifferences_CoupledEntropy_ent_mul_eq_pushEntropy
-- name    : SumsDifferences.CoupledEntropy.ent_mul_eq_pushEntropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:26:32.293818+00:00
-- url     : https://prove2.me/theorems/0a7b3a86-ab13-5c86-a12e-d6fa68f0b677
-- title:
--   Coupled Entropy: ent mul eq push Entropy
-- statement:
--   The Coupled Entropy construction uses the ent mul eq push Entropy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L241-L244
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L241-L244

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

theorem SumsDifferences.CoupledEntropy.ent_mul_eq_pushEntropy (f g : AddMonoidAlgebra ℝ G) :
    ent (f * g) = pushEntropy (f.coeff.support ×ˢ g.coeff.support)
      (productLaw (⇑f.coeff) (⇑g.coeff)) (fun ω => ω.1 + ω.2) := by sorry
