-- Prove2me | Theorems.hex_32.hex_6b.Thm_SumsDifferences_CoupledForms_margFst_mirror
-- name    : SumsDifferences.CoupledForms.margFst_mirror
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:57.96196+00:00
-- url     : https://prove2.me/theorems/326b59eb-16f9-4251-b74e-b7efd5acaa1f
-- title:
--   Coupled Forms: marg Fst mirror
-- statement:
--   The Coupled Forms construction uses the marg Fst mirror property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L78-L82
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L78-L82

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
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.margFst_mirror (Γ : Finset (G × G)) : margFst (mirror Γ) = negMap (margSnd Γ) := by sorry
