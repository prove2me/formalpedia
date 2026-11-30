-- Prove2me | Theorems.hex_00.hex_f7.Thm_MetricTSPSublinear_alg91_valid_core
-- name    : MetricTSPSublinear.alg91_valid_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:09:11.004166+00:00
-- url     : https://prove2.me/theorems/00f7c2c2-48bb-470c-9ba3-d56b8ef3b653
-- title:
--   Lemma 9.1 analysis: the estimator target $L$ is a lower bound on $K$
-- statement:
--   For every run stage of the algorithm of Lemma 9.1 and every value of the cell randomness, and for every lawful implementation of its local computations, the target value
--   $$L=\sum_{\text{regular }P}K_P+\sum_{\text{contracted }P}(A_P-\tau_P)$$
--   is at most the cut LP value $K$ of the metric. This is the validity half of the analysis: the local trees of the cells satisfy the cell constraints (9), contracted cells use fragment shortenings combined along a minimum half-integral cover of the conflict graph (Claim 7.1), and the glued dual solution is feasible (Claim 6.1), so weak duality applies.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §6–7, Claims 6.1 and 7.1, pp.21–24.

import Mathlib
import Definitions.hex_6e.hex_1d.Def_MetricTSPSublinear_alg91
import Definitions.hex_ea.hex_29.Def_MetricTSPSublinear_alg91b

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9 in
theorem alg91_valid_core {n : ℕ} {d : Fin n → Fin n → ℝ} {P : Par} (im : Impl P d) {Mhat : ℝ}
    (him : im.Lawful Mhat) (hd : DoublingMST.IsMetric d) (ωb : ΩB P n) (St : Stage n)
    (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    im.Lpap St ωc ≤ cutLP d Finset.univ := by sorry

end MetricTSPSublinear
