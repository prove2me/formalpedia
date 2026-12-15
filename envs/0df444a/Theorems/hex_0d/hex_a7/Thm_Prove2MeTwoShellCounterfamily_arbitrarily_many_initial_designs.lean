-- Prove2me | Theorems.hex_0d.hex_a7.Thm_Prove2MeTwoShellCounterfamily_arbitrarily_many_initial_designs
-- name    : Prove2MeTwoShellCounterfamily.arbitrarily_many_initial_designs
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:33.070283+00:00
-- url     : https://prove2.me/theorems/0da7d678-d221-5644-bb56-5de51e6b76d8
-- title:
--   The exact shell sequence of the explicit parity lattice
-- statement:
--   For each k≥1, in dimension 4k+2 the lattice of all-even vectors and vectors with first coordinate even and all remaining coordinates odd has its first k squared norms 4,8,…,4k. Those shells are spherical 2-designs. The next shell at squared norm 4k+1 is nonempty and fails the 2-design condition. [Original source](https://arxiv.org/pdf/1401.2891#page=15) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/coulangeon-lazzarini-two-shells/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/coulangeon-lazzarini-two-shells/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CoulangeonLazzariniRealLattice.lean)
-- source:
--   Coulangeon and Lazzarini, Spherical designs and heights of Euclidean lattices, Conjecture 21, §5.3, https://arxiv.org/pdf/1401.2891#page=15

import Definitions.hex_30.hex_74.Def_Prove2MeTwoShellCounterfamily

open Prove2MeTwoShellCounterfamily

open scoped BigOperators

theorem Prove2MeTwoShellCounterfamily.arbitrarily_many_initial_designs (k : ℕ) (hk : 0 < k) :
    (∀ r : ℕ, 0 < r → r < 4*k+1 →
      ((shell (4*k+2) r).Nonempty ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ r = 4*j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → IsDesign (4*k+2) (4*j)) ∧
    (shell (4*k+2) (4*k+1)).Nonempty ∧ ¬ IsDesign (4*k+2) (4*k+1) := by sorry
