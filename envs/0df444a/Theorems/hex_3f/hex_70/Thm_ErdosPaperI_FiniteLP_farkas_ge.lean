-- Prove2me | Theorems.hex_3f.hex_70.Thm_ErdosPaperI_FiniteLP_farkas_ge
-- name    : ErdosPaperI.FiniteLP.farkas_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:42:09.490209+00:00
-- url     : https://prove2.me/theorems/3f70aff8-9c90-4705-8c4c-36495a19dfb3
-- title:
--   Finite LP: farkas ge
-- statement:
--   **Finite Farkas lemma (inequality form).**  If the primal system
--   `x ≥ 0, N x ≥ c` is infeasible, then there is a Farkas certificate `y ≥ 0` with
--   `Nᵀ y ≤ 0` and `⟨c, y⟩ > 0`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L195-L257
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L195-L257

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP

theorem ErdosPaperI.FiniteLP.farkas_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : ι → κ → ℝ) (c : ι → ℝ)
    (hinfeas : ¬ ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, c i ≤ ∑ j, N i j * x j)) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, N i j * y i ≤ 0) ∧ 0 < ∑ i, c i * y i := by sorry

alias «FiniteLP».«farkas_ge» := ErdosPaperI.FiniteLP.farkas_ge
