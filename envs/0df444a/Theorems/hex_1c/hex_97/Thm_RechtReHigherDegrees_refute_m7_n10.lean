-- Prove2me | Theorems.hex_1c.hex_97.Thm_RechtReHigherDegrees_refute_m7_n10
-- name    : RechtReHigherDegrees.refute_m7_n10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:30.567311+00:00
-- url     : https://prove2.me/theorems/1c9704a2-2741-50d8-8ff4-08f97c92fa1b
-- title:
--   Refute m7 n10: Theorem 7: Exact rational refutation at (m=7, n=10, lam=5/2): f_{7,10}(5/2) < -1 (sharp border for n_*(7)=11!)
-- statement:
--   Theorem 7: Exact rational refutation at (m=7, n=10, lam=5/2): f_{7,10}(5/2) < -1 (sharp border for n_*(7)=11!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m7_n10` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L118-L123

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m7_n10 :
    validFamily 10 5 2 ∧
    transferDen 7 10 2 > 0 ∧
    transferNum 7 10 5 2 < -transferDen 7 10 2 := by sorry
