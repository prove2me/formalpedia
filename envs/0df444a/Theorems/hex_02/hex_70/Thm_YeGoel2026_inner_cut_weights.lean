-- Prove2me | Theorems.hex_02.hex_70.Thm_YeGoel2026_inner_cut_weights
-- name    : YeGoel2026.inner_cut_weights
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:25:19.449956+00:00
-- url     : https://prove2.me/theorems/0270231a-4bdb-53f3-9f7b-fcc6f51307c5
-- title:
--   Footnote in the proof of Lemma 5.2: the weights on the inner cut of an unsettled cell
-- statement:
--   For q > 0, beta = 2q/(3q+2) < 2/3, and with alpha = 1/(2q+2), 1 - 2 alpha - beta > 1/3 - 1/(q+1).
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Proof of Lemma 5.2, footnote

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem inner_cut_weights (q : ℝ) (hq : 0 < q) :
    2 * q / (3 * q + 2) < 2 / 3 ∧
      1 / 3 - 1 / (q + 1) < 1 - 2 * (1 / (2 * q + 2)) - 2 * q / (3 * q + 2) := by
  sorry

end YeGoel2026
