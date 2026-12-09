-- Prove2me | Theorems.hex_3c.hex_a9.Thm_TorusFiniteDiffCore_fwdDiff_linear
-- name    : TorusFiniteDiffCore.fwdDiff_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:33:31.053988+00:00
-- url     : https://prove2.me/theorems/3ca92d74-aeab-53cd-84a2-9cc00e09b1ac
-- title:
--   Fwd Diff linear: Theorem 1 (Universal Forward-Difference Linearity):
-- statement:
--   Theorem 1 (Universal Forward-Difference Linearity):
--       For every order k in Nat, functions f, g : Int -> Int, scalar c : Int, and point x : Int:
--         (a) Delta^k (f + g)(x) = Delta^k f(x) + Delta^k g(x)
--         (b) Delta^k (c * f)(x) = c * Delta^k f(x).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.fwdDiff_linear` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L25-L43

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.fwdDiff_linear (k : Nat) (f g : Int → Int) (c x : Int) :
    fwdDiff k (fun t => f t + g t) x = fwdDiff k f x + fwdDiff k g x ∧
    fwdDiff k (fun t => c * f t) x = c * fwdDiff k f x := by sorry
