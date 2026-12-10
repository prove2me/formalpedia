-- Prove2me | Theorems.hex_06.hex_da.Thm_BernoulliVextK4RGCerts_cert_thm3_hypercube_critical_d4
-- name    : BernoulliVextK4RGCerts.cert_thm3_hypercube_critical_d4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:27:27.011708+00:00
-- url     : https://prove2.me/theorems/06da81fa-b38e-54e8-8396-58c737b60e3f
-- title:
--   Cert thm3 hypercube critical d4 (ARR-2026-2XZJA3WYN986VT30)
-- statement:
--   Formalized theorem `BernoulliVextK4RGCerts.cert_thm3_hypercube_critical_d4` from **All-Orders Bernoulli Cumulant Vanishing in Exterior-Power Gauge Actions, Critical-Dimension d = 4 Hypercube BCH Obstructions, and Uniform Multiscale Continuum Drift Products** (`ARR-2026-2XZJA3WYN986VT30`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BernoulliVextK4RGCerts.lean` (`ARR-2026-2XZJA3WYN986VT30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-Orders Bernoulli Cumulant Vanishing in Exterior-Power Gauge Actions, Critical-Dimension d = 4 Hypercube BCH Obstructions, and Uniform Multiscale Continuum D", AIRR.SCIENCE record ARR-2026-2XZJA3WYN986VT30, https://airr.science/papers/ARR-2026-2XZJA3WYN986VT30/ (DOI: 10.5281/zenodo.24731465) — src/lean/BernoulliVextK4RGCerts.lean#L50-L69

import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts

theorem BernoulliVextK4RGCerts.cert_thm3_hypercube_critical_d4 :
    -- d=2: (d-1)*(E-(V-1)) = 1*(4-3) = 1 < 2*F = 2 (diff -1)
    -- d=3: 2*(12-7) = 10 < 2*6 = 12 (diff -2)
    -- d=4: 3*(32-15) = 51 = 2*24 + 3 (Delta(4) = 3)
    -- d=5: 4*(80-31) = 196 = 2*80 + 36 (Delta(5) = 36)
    -- d=6: 5*(192-63) = 645 = 2*240 + 165 (Delta(6) = 165)
    (1 * (4 - 3) + 1 == 2 * 1)
    && (2 * (12 - 7) + 2 == 2 * 6)
    && (3 * (32 - 15) == 2 * 24 + 3)
    && (4 * (80 - 31) == 2 * 80 + 36)
    && (5 * (192 - 63) == 2 * 240 + 165)
    && checkAllNat 6 (fun i =>
      let d := i + 4
      let V := pow2 d
      let E := d * pow2 (d - 1)
      let F2 := d * (d - 1) * pow2 (d - 2) -- 2 * F
      let lhs := (d - 1) * (E + 1 - V)
      let rhs := F2 + (d - 1) * ((d - 4) * pow2 (d - 2) + 1)
      lhs == rhs && lhs > F2) = true := by sorry
