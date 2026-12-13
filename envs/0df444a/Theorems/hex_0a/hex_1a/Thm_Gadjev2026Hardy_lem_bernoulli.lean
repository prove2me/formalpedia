-- Prove2me | Theorems.hex_0a.hex_1a.Thm_Gadjev2026Hardy_lem_bernoulli
-- name    : Gadjev2026Hardy.lem_bernoulli
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:34.938518+00:00
-- url     : https://prove2.me/theorems/0a1a6eda-bf23-5ba9-988c-bf5d71e27929
-- title:
--   Lemma 2.1 (restated as Lemma 2.5): (1+x)^alpha <= 1 + alpha x
-- statement:
--   For x >= -1 and 0 <= alpha <= 1, (1+x)^alpha <= 1 + alpha x.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.1

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_bernoulli {x α : ℝ} (hx : -1 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + x) ^ α ≤ 1 + α * x := by
  sorry

end Gadjev2026Hardy
