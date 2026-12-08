-- Prove2me | Theorems.hex_41.hex_d2.Thm_collatz_reaches_one_on_twenty_nine_residues_mod6561
-- name    : collatz_reaches_one_on_twenty_nine_residues_mod6561
-- status  : Open
-- author  : @studer
-- created : 2026-12-08T19:36:04.045159+00:00
-- url     : https://prove2.me/theorems/41d25d16-62e2-5be0-8ecd-adf453a56c50
-- title:
--   Collatz convergence on a forward sufficient set of 29 residues modulo 6561
-- statement:
--   Prove that every natural number in one of the 29 listed residue classes modulo $6561$ eventually reaches one under the ordinary Collatz map. The listed residues are all positive modulo $6561$, so the hypothesis excludes zero. Together they form a forward sufficient set for the full conjecture.
-- source:
--   Restriction of the Collatz Conjecture mission goal https://prove2.me/theorems/661c9a38-220b-49a9-918a-6e837e45a7cd to the set given by the checked forward-residue theorem modulo 6561. See Monks et al., Theorem 6.4 and Proposition 6.5, https://arxiv.org/abs/1204.3904, for the forward-sufficiency method.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_reaches_one_on_twenty_nine_residues_mod6561 (n : ℕ)
    (hclass : n % 6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ)) :
    ∃ m : ℕ, collatzStep^[m] n = 1 := by sorry
