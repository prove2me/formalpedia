-- Prove2me | Theorems.hex_33.hex_0d.Thm_TorusFiniteDiffCore_fwdDiff_sumUpTo
-- name    : TorusFiniteDiffCore.fwdDiff_sumUpTo
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:34:37.596626+00:00
-- url     : https://prove2.me/theorems/330d6e69-bd87-5904-913d-d27bd7886e9b
-- title:
--   Fwd Diff sum Up To (ARR-2026-35T3DP66VF8YK9DC)
-- statement:
--   Formalized theorem `TorusFiniteDiffCore.fwdDiff_sumUpTo` from **Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Torus Approximations** (`ARR-2026-35T3DP66VF8YK9DC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L73-L83

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.fwdDiff_sumUpTo (k n : Nat) (F : Nat → Int → Int) (x : Int) :
    fwdDiff k (fun t => sumUpTo n (fun j => F j t)) x =
      sumUpTo n (fun j => fwdDiff k (F j) x) := by sorry
