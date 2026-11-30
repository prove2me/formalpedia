-- Prove2me | Theorems.hex_0a.hex_60.Thm_ErdosPaperI_FiniteLP_conic_caratheodory
-- name    : ErdosPaperI.FiniteLP.conic_caratheodory
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:58.491208+00:00
-- url     : https://prove2.me/theorems/0a6019fe-7ed1-404c-bd61-4d345b55d72e
-- title:
--   Finite LP: conic caratheodory
-- statement:
--   The Finite LP construction uses the conic caratheodory property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L100-L166
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L100-L166

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP
set_option maxHeartbeats 2000000

theorem ErdosPaperI.FiniteLP.conic_caratheodory {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (v : κ → EuclideanSpace ℝ ι) (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∃ (d : κ → ℝ) (s : Finset κ), (∀ k, 0 ≤ d k) ∧ (∀ k ∉ s, d k = 0) ∧
      LinearIndepOn ℝ v s ∧ (∑ k ∈ s, d k • v k) = ∑ k, c k • v k := by sorry

alias «FiniteLP».«conic_caratheodory» := ErdosPaperI.FiniteLP.conic_caratheodory
