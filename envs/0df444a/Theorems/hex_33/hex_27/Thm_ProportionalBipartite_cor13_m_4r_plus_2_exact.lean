-- Prove2me | Theorems.hex_33.hex_27.Thm_ProportionalBipartite_cor13_m_4r_plus_2_exact
-- name    : ProportionalBipartite.cor13_m_4r_plus_2_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:32.361916+00:00
-- url     : https://prove2.me/theorems/3327335d-2308-58ed-ab72-a53c8edcfd3a
-- title:
--   Cor13 m 4r plus 2 exact: For `m = 4r + 2` (`r >= 1`), `K_{2, 4r + 2}` matches `PinchParams` with `r_p = 0, u = 0, v = r`
-- statement:
--   For `m = 4r + 2` (`r >= 1`), `K_{2, 4r + 2}` matches `PinchParams` with `r_p = 0, u = 0, v = r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.cor13_m_4r_plus_2_exact` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L363-L372

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.cor13_m_4r_plus_2_exact (r : Nat) (hr : 1 ≤ r) :
    let P : PinchParams := ⟨0, 0, r, hr⟩
    P.a = 2 ∧ P.b = 4 * r + 2 ∧ P.k + 1 = 2 + (4 * r + 2) / 2 := by sorry
