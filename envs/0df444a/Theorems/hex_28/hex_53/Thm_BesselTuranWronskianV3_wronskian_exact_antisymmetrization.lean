-- Prove2me | Theorems.hex_28.hex_53.Thm_BesselTuranWronskianV3_wronskian_exact_antisymmetrization
-- name    : BesselTuranWronskianV3.wronskian_exact_antisymmetrization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:13:15.982192+00:00
-- url     : https://prove2.me/theorems/28537cfc-0a4a-5212-8bd3-4945b91a1bb4
-- title:
--   Wronskian exact antisymmetrization: (2.1) Non-circular exact Wronskian antisymmetrization for arbitrary truncation N:
-- statement:
--   (2.1) Non-circular exact Wronskian antisymmetrization for arbitrary truncation N:
--       (sum_{m=1}^N m A_m C_m) * (sum_{n=1}^N B_n S_n) - (sum_{m=1}^N A_m S_m) * (sum_{n=1}^N n B_n C_n)
--         = sum_{1 <= m < n <= N} (A_m B_n - A_n B_m) * (m C_m S_n - n S_m C_n).
--       With C_k = cos(k t), S_k = sin(k t) and 2*(m cos(mt) sin(nt) - n sin(mt) cos(nt))
--         = (m - n) sin((m + n) t) + (m + n) sin((n - m) t),
--       multiplying by 2 proves W_N(t) = 2 * (F_{A,N}'(t) F_{B,N}(t) - F_{A,N}(t) F_{B,N}'(t)) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.wronskian_exact_antisymmetrization` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L239-L278

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.wronskian_exact_antisymmetrization (N : Nat) (A B S C : Nat -> Int) :
    sum1N N (fun m => (m : Int) * A m * C m) * sum1N N (fun n => B n * S n) -
    sum1N N (fun m => A m * S m) * sum1N N (fun n => (n : Int) * B n * C n) =
    sumPairs N (fun m n =>
      (A m * B n - A n * B m) * ((m : Int) * C m * S n - (n : Int) * S m * C n)) := by sorry
