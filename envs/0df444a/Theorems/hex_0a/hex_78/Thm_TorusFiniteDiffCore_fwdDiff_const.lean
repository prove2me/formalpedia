-- Prove2me | Theorems.hex_0a.hex_78.Thm_TorusFiniteDiffCore_fwdDiff_const
-- name    : TorusFiniteDiffCore.fwdDiff_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:34:28.556395+00:00
-- url     : https://prove2.me/theorems/0a78d078-9f92-5869-b7e6-d7a035e107bf
-- title:
--   Fwd Diff const: Helper: constant functions have zero first forward difference
-- statement:
--   Helper: constant functions have zero first forward difference.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.fwdDiff_const` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L54-L61

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.fwdDiff_const (k : Nat) (c x : Int) :
    fwdDiff (k + 1) (fun _ => c) x = 0 := by sorry
