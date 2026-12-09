-- Prove2me | Theorems.hex_00.hex_a0.Thm_KoszulWordleCore_sumFinInt_add
-- name    : KoszulWordleCore.sumFinInt_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:08:33.651469+00:00
-- url     : https://prove2.me/theorems/00a00f62-5b60-5002-a637-743bcc819d96
-- title:
--   Sum Fin Int add (ARR-2026-0AP007VWQM9T0879)
-- statement:
--   Formalized theorem `KoszulWordleCore.sumFinInt_add` from **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KoszulWordleCore.lean` (`ARR-2026-0AP007VWQM9T0879`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean#L173-L177

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem KoszulWordleCore.sumFinInt_add {m : Nat} (f g : Fin m → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by sorry
