-- Prove2me | Theorems.hex_29.hex_8b.Thm_Noncomputability_Advances_classical_cut
-- name    : Noncomputability.Advances.classical_cut
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:14:16.118227+00:00
-- url     : https://prove2.me/theorems/298b382f-b356-547d-9ba0-eb1a0a78ff34
-- title:
--   Strict lower bounds on classical capacity are computably enumerable
-- statement:
--   The input consists of a channel's two dimensions, the exact real rational entries of its unnormalized Choi matrix and a rational threshold $r$. For $n\ge1$, write $c_n$ for the optimized Holevo information per use over $n$ copies of the channel $N$, in bits. The classical capacity is $C(N)=\sup_{n\ge1}c_n(N)$.
--
--   There is a single algorithm whose acceptance on every valid input is equivalent to
--
--   $$
--   r<C(N).
--   $$
--
--   Equality is excluded. This search gives one side of the Turing reduction for uniform estimation.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–150 and 178–204.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.classical_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.C := by sorry
