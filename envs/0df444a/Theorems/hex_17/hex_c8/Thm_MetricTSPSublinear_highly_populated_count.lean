-- Prove2me | Theorems.hex_17.hex_c8.Thm_MetricTSPSublinear_highly_populated_count
-- name    : MetricTSPSublinear.highly_populated_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:26:02.900126+00:00
-- url     : https://prove2.me/theorems/17c8a6c2-a011-5112-b820-eff9f0e320b4
-- title:
--   Claim 8.15: at most $n^{1-a}$ highly-populated cells
-- statement:
--   The count of highly-populated cells used in the proof of **Claim 8.15** of Azarmehr–Behnezhad. Section 7 calls an interval cell $P$ *highly-populated* if $|V_P|\ge n^a$, and Claim 8.15 uses "There are at most $n^{1-a}$ highly-populated interval cells, each of length at most $\ell$."
--
--   **Setting.** $V$ is a finite vertex set with $|V|=n$. Every vertex $v$ is mapped to exactly one cell $\mathrm{cell}(v)$ (the cell containing $q_v$), so the sets $V_P=\{v:\mathrm{cell}(v)=P\}$ partition $V$. Let $t>0$; in the paper $t=n^a$.
--
--   **Claim.**
--   $$\#\{P:\ |V_P|\ge t\}\ \le\ \frac{n}{t} .$$
--
--   With $t=n^a$ this gives at most $n^{1-a}$ highly-populated cells.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7 (definition of highly-populated cells, p.22) and proof of Claim 8.15 (p.32)

import Mathlib

namespace MetricTSPSublinear

theorem highly_populated_count {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq κ] (cell : V → κ) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun P : κ => t ≤ ((Finset.univ.filter (fun v => cell v = P)).card : ℝ))).card : ℝ)
      ≤ Fintype.card V / t := by sorry

end MetricTSPSublinear
