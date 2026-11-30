-- Prove2me | Theorems.hex_07.hex_61.Thm_MetricTSPSublinear_alg91e_lemma_8_1
-- name    : MetricTSPSublinear.alg91e_lemma_8_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:49:15.232798+00:00
-- url     : https://prove2.me/theorems/0761de29-e311-4d9c-8ca9-752d459d6b17
-- title:
--   Lemma 9.1 analysis: Lemma 8.1 for the algorithm (explicit edge code)
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ with $M\le\widehat M\le(1+c\varepsilon)M$, $n\ge n_0$, a lawful implementation, good base samples and a run stage, the average over the cell randomness of
--   $$L_{\mathrm{obj}}=\sum_{\text{regular }P}K_P+\sum_{\text{contracted }P}(A_P-2\tau_P)$$
--   is at least $K-\mathrm{errAlg}$, where the error budget $\mathrm{errAlg}$ is $O(D)+0.91\,\varepsilon\widehat M$. This is Lemma 8.1 of the paper instantiated for the algorithm's own objects (core, cells, fragments oriented by the rooted MSF).
--
--   This is the version for the definitions `MetricTSPSublinear_alg91e`/`alg91be`, which break ties by the explicit edge code $\min(u,v)n+\max(u,v)$.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §8, Lemma 8.1, pp.25–33.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
theorem alg91e_lemma_8_1 {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hM2 : Mhat ≤ (1 + c * P.ε) * DoublingMST.mstWeight d) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) :
    cutLP d Finset.univ - errAlg P d Mhat ≤ MTSPS8E.avg (fun ωc => im.Lobj St ωc) := by sorry

end MetricTSPSublinear
