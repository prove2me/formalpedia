-- Prove2me | Theorems.hex_15.hex_5b.Thm_SumsDifferences_CoupledEntropy_pushEntropy_reindex
-- name    : SumsDifferences.CoupledEntropy.pushEntropy_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:00:58.700036+00:00
-- url     : https://prove2.me/theorems/155bd0b7-5f38-4904-aa68-fb41184db439
-- title:
--   Coupled Entropy: push Entropy reindex
-- statement:
--   Reindexing a law along an injective map does not change the entropy of any random
--   variable.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L46-L59
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L46-L59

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
variable {ι ι' α : Type*}

theorem SumsDifferences.CoupledEntropy.pushEntropy_reindex [DecidableEq ι'] [DecidableEq α] {Ω : Finset ι} {p : ι → ℝ}
    {p' : ι' → ℝ} (e : ι → ι') (he : Set.InjOn e Ω) (hp : ∀ i ∈ Ω, p' (e i) = p i)
    (φ : ι' → α) :
    pushEntropy Ω p (fun i => φ (e i)) = pushEntropy (Ω.image e) p' φ := by sorry
