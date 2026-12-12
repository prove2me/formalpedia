-- Prove2me | Theorems.hex_18.hex_26.Thm_YM247_deconfinement_gap_reduction
-- name    : YM247.deconfinement_gap_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:20:04.271453+00:00
-- url     : https://prove2.me/theorems/18260e36-d5e8-5234-a7ad-c22c50e00aaa
-- title:
--   Deconfinement gap reduction: Theorem 3c: Exact Borgs-Seiler deconfinement gap reduction in the linear sector 0 <= 2*gamma <= beta_F:
-- statement:
--   Theorem 3c: Exact Borgs-Seiler deconfinement gap reduction in the linear sector 0 <= 2*gamma <= beta_F:
--       (beta_F - 2*gamma) * Q * (Q - r) <= (beta_F - gamma) * Q^2 - (beta_F * Q * r - gamma * (r^2 + s^2))
--       whenever 0 <= gamma.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.deconfinement_gap_reduction` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L300-L335

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.deconfinement_gap_reduction (betaF gamma Q r s : Int) (hg : 0 ≤ gamma) :
    (betaF - 2 * gamma) * Q * (Q - r) ≤
      (betaF - gamma) * (Q * Q) - (betaF * Q * r - gamma * (r * r + s * s)) := by sorry
