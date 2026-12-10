-- Prove2me | Theorems.hex_1e.hex_99.Thm_RechtReHigherDegrees_refute_upper_m22_n24
-- name    : RechtReHigherDegrees.refute_upper_m22_n24
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:04.382314+00:00
-- url     : https://prove2.me/theorems/1e9926fa-b5ae-540d-b9a6-e51a55e146e0
-- title:
--   Refute upper m22 n24: Theorem 11: Explicit upper-bound refutation at (m=22, n=24, lam=11/4): f_{22,24}(11/4) > +1
-- statement:
--   Theorem 11: Explicit upper-bound refutation at (m=22, n=24, lam=11/4): f_{22,24}(11/4) > +1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_upper_m22_n24` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L150-L155

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_upper_m22_n24 :
    validFamily 24 11 4 ∧
    transferDen 22 24 4 > 0 ∧
    transferNum 22 24 11 4 > transferDen 22 24 4 := by sorry
