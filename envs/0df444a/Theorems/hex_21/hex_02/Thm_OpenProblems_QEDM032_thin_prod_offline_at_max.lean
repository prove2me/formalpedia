-- Prove2me | Theorems.hex_21.hex_02.Thm_OpenProblems_QEDM032_thin_prod_offline_at_max
-- name    : OpenProblems.QEDM032.thin_prod_offline_at_max
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-02T19:52:34.678964+00:00
-- url     : https://prove2.me/theorems/21021ff0-c1b0-5546-a932-df67b9129cc4
-- title:
--   QED-M032: the offline thin-product theorem at $\varepsilon = 0.17843$
-- statement:
--   **The offline thin-product theorem at the endpoint $\varepsilon = 0.17843$.**
--
--   There is $\gamma > 0$ such that for every entry-size exponent $K$ some deterministic word-RAM algorithm computes the requested entries of an $N\times D$ by $D\times N$ integer product, with $1 \le D \le N^{0.17843}$, in $O(N^2/D^{\gamma})$ steps.
--
--   This is Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16, at the endpoint $\varepsilon = 17843/100000 = 0.17843$. The paper proves the statement for every $\varepsilon < \varepsilon_{ex} = 0.17843\ldots$, and its numerical certificate gives $\varepsilon_{ex} > 100000/560443 > 0.17843$. The algorithm is the pruned Schönhage/Coppersmith recursion with Schönhage's five-term partial-product tensor, analysed with Majdoddin's exact leaf count (arXiv:2610.17420, Lemma 6.1) without the threshold split that confines the online analysis to $\varepsilon < \ln 4/(5\ln 5)$. The paper states $2 \le D$; the case $D = 1$ is the trivial algorithm that multiplies the single row entry by the single column entry for each requested pair, which costs at most $N^2$ steps.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16 (https://hexagonmath.org/pdf/2611.00388v1); building on Majdoddin, arXiv:2610.17420, Lemma 6.1 and Section 8.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

namespace OpenProblems.QEDM032
theorem thin_prod_offline_at_max : Good (17843 / 100000) := by sorry
end OpenProblems.QEDM032
