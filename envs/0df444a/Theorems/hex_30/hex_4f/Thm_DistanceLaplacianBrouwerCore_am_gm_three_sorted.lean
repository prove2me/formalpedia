-- Prove2me | Theorems.hex_30.hex_4f.Thm_DistanceLaplacianBrouwerCore_am_gm_three_sorted
-- name    : DistanceLaplacianBrouwerCore.am_gm_three_sorted
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:59:36.47569+00:00
-- url     : https://prove2.me/theorems/304fb036-6b2b-5c83-ab37-ed36dd042e84
-- title:
--   Am gm three sorted: Sorted 3-term Nat AM-GM core: for all a b c, 27 a(a+b)(a+b+c) <= (3a + 2b + c)^3
-- statement:
--   Sorted 3-term Nat AM-GM core: for all a b c, 27 a(a+b)(a+b+c) <= (3a + 2b + c)^3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianBrouwerCore.am_gm_three_sorted` from `src/lean/DistanceLaplacianBrouwerCore.lean` (`ARR-2026-5VQH8XHREM9JRBJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean#L53-L140

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem DistanceLaplacianBrouwerCore.am_gm_three_sorted (a b c : Nat) :
    27 * a * (a + b) * (a + b + c) ≤
      (a + (a + b) + (a + b + c)) * (a + (a + b) + (a + b + c)) * (a + (a + b) + (a + b + c)) := by sorry
