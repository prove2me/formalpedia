-- Prove2me | Theorems.hex_40.hex_38.Thm_LovaszTriangleFree_g41_gauss_period_strictly_above_minus_49_10
-- name    : LovaszTriangleFree.g41_gauss_period_strictly_above_minus_49_10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:41:44.392538+00:00
-- url     : https://prove2.me/theorems/4038da69-891f-5207-96dc-d55b32b0feef
-- title:
--   G41 gauss period strictly above minus 49 10: T3: Homogenized rational positivity proving λ_min(G_41) > -49/10 for all rationals p/q ≤ -49/10
-- statement:
--   T3: Homogenized rational positivity proving λ_min(G_41) > -49/10 for all rationals p/q ≤ -49/10.
--       Writing 10*p = -(49*q + s) with s ≥ 0 and q > 0:
--       10^4 * (p^4 + p^3 q - 15 p^2 q^2 + 18 p q^3 - 4 q^4)
--         = s^4 + 186 s^3 q + 11436 s^2 q^2 + 233566 s q^3 + 64811 q^4 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.g41_gauss_period_strictly_above_minus_49_10` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L93-L121

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.g41_gauss_period_strictly_above_minus_49_10 (p q s : Int) (hq : 0 < q) (hs : 0 ≤ s)
    (hrel : 10 * p = -(49 * q + s)) :
    0 < 10000 * (p * p * p * p + p * p * p * q - 15 * p * p * q * q +
                 18 * p * q * q * q - 4 * q * q * q * q) := by sorry
