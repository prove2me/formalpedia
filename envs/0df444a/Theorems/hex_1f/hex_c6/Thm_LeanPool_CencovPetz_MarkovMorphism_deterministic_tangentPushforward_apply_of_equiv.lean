-- Prove2me | Theorems.hex_1f.hex_c6.Thm_LeanPool_CencovPetz_MarkovMorphism_deterministic_tangentPushforward_apply_of_equiv
-- name    : LeanPool.CencovPetz.MarkovMorphism.deterministic_tangentPushforward_apply_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:26:00.518577+00:00
-- url     : https://prove2.me/theorems/1fc66cae-d4f2-45f2-969e-e17516c6d0bf
-- title:
--   Markov Morphism: deterministic tangent Pushforward apply of equiv
-- statement:
--   The Markov Morphism construction uses the deterministic tangent Pushforward apply of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CencovPetz/PermutationInvariance.lean#L83-L105
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CencovPetz/PermutationInvariance.lean#L83-L105

module
public import Definitions.hex_ff.hex_93.Def_LeanPool_CencovPetz_SufficientStatistic
public import Definitions.hex_fe.hex_86.Def_LeanPool_CencovPetz_MonotoneMetric
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Definitions.hex_58.hex_a3.Def_LeanPool_CencovPetz_LeftInverseIsometry
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_7a.hex_bd.Def_LeanPool_CencovPetz_PermutationInvariance
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
variable {α β : Type u} [Fintype α] [Fintype β]
open LeanPool.CencovPetz.MarkovMorphism

theorem LeanPool.CencovPetz.MarkovMorphism.deterministic_tangentPushforward_apply_of_equiv
    (e : α ≃ β) (u : tangentSpace (α := α)) (b : β) :
    ((MarkovMorphism.deterministic (α := α) (β := β)
        (g := (e : α → β))
        e.surjective).tangentPushforward
        u : β → ℝ) b =
      (u : α → ℝ) (e.symm b) := by sorry
