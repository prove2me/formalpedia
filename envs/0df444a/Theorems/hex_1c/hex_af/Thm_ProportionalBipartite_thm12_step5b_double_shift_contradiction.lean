-- Prove2me | Theorems.hex_1c.hex_af.Thm_ProportionalBipartite_thm12_step5b_double_shift_contradiction
-- name    : ProportionalBipartite.thm12_step5b_double_shift_contradiction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:20.513134+00:00
-- url     : https://prove2.me/theorems/1caf811c-0867-5253-a57a-13ed3bd21e2a
-- title:
--   Thm12 step5b double shift contradiction: Step 5b (`s_1 >= 1` Disjoint `U + T_1` Double-Shift Contradiction):
-- statement:
--   Step 5b (`s_1 >= 1` Disjoint `U + T_1` Double-Shift Contradiction):
--     Condition U slack on `U` gives `|U| >= u1' + u2'`, while all colors of
--     `L(u_1) \ (C_A u W(U))` and `L(u_2) \ (C_A u W(U))` have size 2 inside
--     `B \ ({w_1} u U)`. Together with `a_1 <= 2`, `a_2 = 1`, and `|B \ {w_1}| = 2k - 4`,
--     this forces `a_1 >= 3`, contradiction!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.thm12_step5b_double_shift_contradiction` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L340-L354

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.thm12_step5b_double_shift_contradiction (k u_size a1 u1 u2 : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (hu1 : u1 + a1 ≤ k) (hu2 : u2 + 1 ≤ k)
    (hU : u1 + u2 ≤ u_size)
    (hB1 : u_size + 2 * (k - a1 - u1) ≤ 2 * k - 4)
    (hB2 : u_size + 2 * (k - 1 - u2) ≤ 2 * k - 4) : False := by sorry
