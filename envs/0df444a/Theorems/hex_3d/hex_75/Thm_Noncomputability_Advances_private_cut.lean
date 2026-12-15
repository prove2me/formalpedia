-- Prove2me | Theorems.hex_3d.hex_75.Thm_Noncomputability_Advances_private_cut
-- name    : Noncomputability.Advances.private_cut
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:40.597027+00:00
-- url     : https://prove2.me/theorems/3d751db4-2432-5526-be5b-f0c223cedb03
-- title:
--   Strict lower bounds on private capacity are computably enumerable
-- statement:
--   The input consists of a channel's two dimensions, the exact real rational entries of its unnormalized Choi matrix and a rational threshold $r$. For $n\ge1$, write $p_n$ for the optimized private information per use over $n$ copies of the channel $N$, in bits. The private capacity is $P(N)=\sup_{n\ge1}p_n(N)$.
--
--   There is a single algorithm whose acceptance on every valid input is equivalent to
--
--   $$
--   r<P(N).
--   $$
--
--   Equality is excluded. This search gives one side of the Turing reduction for uniform estimation.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–150 and 178–204.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.private_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.P := by sorry
