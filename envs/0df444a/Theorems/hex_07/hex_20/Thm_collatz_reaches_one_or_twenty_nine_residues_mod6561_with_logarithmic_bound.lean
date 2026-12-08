-- Prove2me | Theorems.hex_07.hex_20.Thm_collatz_reaches_one_or_twenty_nine_residues_mod6561_with_logarithmic_bound
-- name    : collatz_reaches_one_or_twenty_nine_residues_mod6561_with_logarithmic_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:51:07.690755+00:00
-- url     : https://prove2.me/theorems/072029ff-5d57-5d10-a95b-b354f6e44999
-- title:
--   Logarithmic hitting-time bound for 29 Collatz residue classes modulo 6561
-- statement:
--   For every positive integer $n$, its ordinary Collatz orbit reaches 1 or a member of the 29 displayed residue classes within $2(145(\lfloor\log_2 n\rfloor+1)+\max(128,\lfloor\log_2 n\rfloor+11))$ ordinary steps.
-- source:
--   Quantitative refinement using the packed residue certificate of https://prove2.me/theorems/d2896080-b466-507f-b7e1-3b8f038e7841 and the sufficient-set framework of Monks et al., https://arxiv.org/abs/1204.3904.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_reaches_one_or_twenty_nine_residues_mod6561_with_logarithmic_bound (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ≤ 2 * (145 * (n.log2 + 1) + max 128 (n.log2 + 11)) ∧
      (collatzStep^[t] n = 1 ∨
        collatzStep^[t] n % 6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ)) := by sorry
