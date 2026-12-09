-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case1_neg_Fu_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:35:54.341885+00:00
-- url     : https://prove2.me/submissions/de2cf903-7c69-4ba1-88b5-88a9a901209a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : AbelianGroup α) (e u : α)
    (he : G.add e e = G.zero) :
    G.add (G.add (G.add G.zero e) (G.neg u)) (G.add e u) = G.zero := by
  rw [G.zero_add]
  rw [G.add_assoc e (G.neg u) (G.add e u)]
  rw [G.add_comm e u]
  rw [← G.add_assoc (G.neg u) u e]
  rw [G.add_comm (G.neg u) u, G.add_neg, G.zero_add, he]
