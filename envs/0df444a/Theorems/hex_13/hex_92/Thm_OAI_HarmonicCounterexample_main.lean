-- Prove2me | Theorems.hex_13.hex_92.Thm_OAI_HarmonicCounterexample_main
-- name    : OAI.HarmonicCounterexample.main
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T22:54:14.256528+00:00
-- url     : https://prove2.me/theorems/1392895a-5f8a-556a-88bd-efc427cfcfe7
-- title:
--   Theorem 1.1 — a complete metric with Ric ≥ 0 whose harmonic functions of growth at most k outnumber the Euclidean count
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** There are an even integer $n \ge 8$, an integer $k \ge 2$, and a complete smooth metric $g$ on $\mathbb{R}^n$ such that $\mathrm{Ric}_g \ge 0$ and $h_k(\mathbb{R}^n, g) > h_k(\mathbb{R}^n, g_{\mathrm{E}})$. The metric is Euclidean near the origin, and its asymptotic volume ratio satisfies $0 < \lim_{R \to \infty} \frac{\mathrm{vol}_g B_g(0, R)}{\omega_n R^n} < 1$, where $\omega_n$ is the volume of the Euclidean unit ball.”
--
--   The statement is `MainClaim` of the bundle `Def_HarmonicDimensionComparison`: there exist natural numbers $n$ and $k$ and a smooth metric $g$ on $\mathbb{R}^n$ with $n$ even, $n \ge 8$ and $k \ge 2$ such that
--
--   - $g$ is complete for its Riemannian distance $d_g$ (infimum of the lengths of $C^1$ paths, with every $d_g$-Cauchy sequence converging);
--   - $g$ has nonnegative Ricci curvature;
--   - $g$ is the identity matrix on some coordinate ball about the origin;
--   - $\mathrm{vol}_g\{d_g(0, \cdot) < R\} / (\omega_n R^n)$ tends, as $R \to \infty$, to a limit strictly between $0$ and $1$;
--   - there are $\binom{n+k-1}{k} + \binom{n+k-2}{k-1} + 1$ linearly independent smooth functions $u_i$ with $\Delta_g u_i = 0$ and $|u_i(x)| \le C_i (1 + d_g(0, x))^k$ everywhere, for constants $C_i \ge 0$.
--
--   *Formalization note.* The paper's inequality $h_k(\mathbb{R}^n, g) > h_k(\mathbb{R}^n, g_{\mathrm{E}})$ appears here as the existence of one more linearly independent function of $\mathcal{H}_k(\mathbb{R}^n, g)$ than the number `euclideanDimension n k`, which is the right side of the paper's formula (1.1), $\binom{n+k-1}{k} + \binom{n+k-2}{k-1}$. The statement does not mention the flat metric $g_{\mathrm{E}}$ or assert that this number is $h_k(\mathbb{R}^n, g_{\mathrm{E}})$. The base point is the origin.
--
--   The paper's further conclusions, such as the nonunique tangent cones at infinity of its abstract and the choices $n = 16$, $k = 50000$ permitted by its Appendix A, are not part of this statement.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HarmonicGrowth.lean (result family 361), Apache License 2.0

import Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison

namespace OAI.HarmonicCounterexample

theorem main : MainClaim := by
  sorry

end OAI.HarmonicCounterexample
