-- Prove2me | Theorems.hex_45.hex_d8.Thm_PvsNP_exists_sample_with_small_intersections_of_power
-- name    : PvsNP.exists_sample_with_small_intersections_of_power
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T07:23:40.294529+00:00
-- url     : https://prove2.me/theorems/45d896bf-267f-4f69-beea-59c015271ffe
-- title:
--   A fixed-size sample meeting each bounded test set in few points
-- statement:
--   Let an ambient finite set have size U. Each of F test sets has at most K elements and is contained in the ambient set. If 0 ≤ r ≤ L ≤ U and F(KL)^r < U^r, there is an L-element sample meeting each test set in fewer than r elements.
-- source:
--   Finite-family union bound in the probabilistic construction of subspace-evasive sets. See Dvir and Lovett, Subspace Evasive Sets, https://www.cs.princeton.edu/~zdvir/papers/DL12.pdf, introduction. This formulation applies to arbitrary finite test sets and exact sample sizes.

import Mathlib

set_option autoImplicit false

theorem PvsNP.exists_sample_with_small_intersections_of_power {A Test : Type}
    [DecidableEq A] [DecidableEq Test]
    (ambient : Finset A) (tests : Finset Test) (observed : Test → Finset A)
    (r draws capacity : ℕ) (rFits : r ≤ draws) (drawsFit : draws ≤ ambient.card)
    (within : ∀ t ∈ tests, observed t ⊆ ambient)
    (bounded : ∀ t ∈ tests, (observed t).card ≤ capacity)
    (powerBudget : tests.card * (capacity * draws)^r < ambient.card^r) :
    ∃ sample ∈ ambient.powersetCard draws,
      ∀ t ∈ tests, (sample ∩ observed t).card < r := by sorry
