-- Prove2me | Theorems.hex_23.hex_3a.Thm_MindUploadOpen_MixedConvexDimension_singletons_common_word_obstruction
-- name    : MindUploadOpen.MixedConvexDimension.singletons_common_word_obstruction
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:25:02.79259+00:00
-- url     : https://prove2.me/theorems/233aef17-75cf-5228-a045-3e0377797730
-- title:
--   Known result 2.1: a dimension lower bound from singleton activity and common activity of three cells
-- statement:
--   If a code contains the singleton activity patterns of three distinct cells and a pattern containing all three cells, then the minimal dimension of a general convex realization exists and is greater than 1.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Proposition 2.1. Existence of some finite-dimensional convex realization is the general result of Franke–Muthiah, Theorem 1; the hypotheses here give at least four nonempty codewords, so its small-code boundary conventions are irrelevant.

import Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension

noncomputable section
open MindUploadOpen.MixedConvexDimension

theorem MindUploadOpen.MixedConvexDimension.singletons_common_word_obstruction
    (n : ℕ) (C : Code n) (i j k : Fin n) (σ : Finset (Fin n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : {i} ∈ C) (hj : {j} ∈ C) (hk : {k} ∈ C)
    (hσ : σ ∈ C) (hiσ : i ∈ σ) (hjσ : j ∈ σ) (hkσ : k ∈ σ) :
    ∃ d : ℕ, 1 < d ∧ MinimalConvexDimension n C d := by
  sorry
