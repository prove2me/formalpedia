-- Prove2me | Theorems.hex_1c.hex_ec.Thm_Miyadera2026_small_n
-- name    : Miyadera2026.small_n
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:48:49.923522+00:00
-- url     : https://prove2.me/theorems/1cecf286-cf66-5964-9cfa-92b89dfc4008
-- title:
--   Proposition 7.14: 7 <= n <= 242
-- statement:
--   For $7\le n\le242$: $D_i(n)<0$ if $i=2$ or $i=n-3$, and $D_i(n)>0$ otherwise. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Proposition 7.14

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem small_n (n : ℕ) (hn : 7 ≤ n) (hn' : n ≤ 242) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧ (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i) := by sorry

end Miyadera2026
