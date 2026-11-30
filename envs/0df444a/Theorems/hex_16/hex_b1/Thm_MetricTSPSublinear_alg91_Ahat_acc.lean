-- Prove2me | Theorems.hex_16.hex_b1.Thm_MetricTSPSublinear_alg91_Ahat_acc
-- name    : MetricTSPSublinear.alg91_Ahat_acc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:09:01.793791+00:00
-- url     : https://prove2.me/theorems/16b16efe-3b46-4f25-8910-83f2b94ec5ab
-- title:
--   Lemma 9.1 analysis: the importance-sampling estimate $\widehat A$ is accurate
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ with $M\le\widehat M$, $n\ge n_0$, a lawful implementation, good base samples and a run stage, the importance-sampling estimate $\widehat A$ of the total contracted-cell weight $A$ (sampling vertices with coin-discretized probabilities proportional to $d(v,S_{\mathrm{root}})$) satisfies
--   $$\Pr\bigl[\,|\widehat A-A|>\varepsilon\widehat M\,\bigr]\le\tfrac1{24}$$
--   over the estimation randomness.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9.2.1, Claim 9.5, p.37.

import Mathlib
import Definitions.hex_6e.hex_1d.Def_MetricTSPSublinear_alg91
import Definitions.hex_ea.hex_29.Def_MetricTSPSublinear_alg91b

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9 in
theorem alg91_Ahat_acc {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ |AhatAlg P d Mhat im St ωc ωe.1 - im.A St ωc| ≤ P.ε * Mhat) ≤ 1 / 24 := by sorry

end MetricTSPSublinear
