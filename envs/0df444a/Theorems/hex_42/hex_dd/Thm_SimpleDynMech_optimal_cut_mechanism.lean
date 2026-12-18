-- Prove2me | Theorems.hex_42.hex_dd.Thm_SimpleDynMech_optimal_cut_mechanism
-- name    : SimpleDynMech.optimal_cut_mechanism
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:27:08.396951+00:00
-- url     : https://prove2.me/theorems/42dd8583-7fe6-5053-bd93-fe5a7ca98b9f
-- title:
--   Optimal feasible mechanisms with finite cutoff mixtures
-- statement:
--   There is a feasible anonymous mechanism maximizing revenue among all feasible anonymous mechanisms whose allocation in every period is a mixture of two binary cutoffs. With unlimited supply one cutoff suffices. More generally the bound is $k+1$ for $k$ copies of the inventory inequality, with unlimited supply assumed when $k=0$. This conclusion gives the allocation structure before converting it into a price menu.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorems 1 and 2, p. 17, step allocations for constrained and unconstrained inventory.

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
open SimpleDynMech Set

theorem SimpleDynMech.optimal_cut_mechanism (m : Market) (k : ℕ) (hI : k = 0 → (m.T:ℝ) ≤ m.I) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      ∀ t < m.T, CutMixture (k+1) (M.r t) := by sorry
