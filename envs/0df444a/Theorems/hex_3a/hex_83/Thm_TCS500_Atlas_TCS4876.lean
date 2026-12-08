-- Prove2me | Theorems.hex_3a.hex_83.Thm_TCS500_Atlas_TCS4876
-- name    : TCS500.Atlas.TCS4876
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:11.294483+00:00
-- url     : https://prove2.me/theorems/3a83ae48-f863-5a39-bb4b-d0e01edc01b4
-- title:
--   Algorithmic threshold for random k-SAT (TCS-4876)
-- statement:
--   Does the randomized polynomial-time satisfying-assignment threshold for random $k$-SAT satisfy
--
--   $$
--   \lim_{k\to\infty}\frac{\alpha_{\mathrm{alg}}(k)}{2^{k}\ln(k)/k}=1?
--   $$
--
--    For each fixed $k$, $\alpha_{\mathrm{alg}}(k)$ is the supremum of constant clause densities at which some polynomial-time algorithm finds a satisfying assignment with probability tending to one as the number $n$ of variables tends to infinity. The distribution and quantifiers are specified below.
--
--   Fix an integer $k\geq3$ and a real constant density $\alpha\geq0$. On Boolean variables $x_{1},\ldots,x_{n}$, generate $m=\lfloor\alpha n\rfloor$ ordered clauses. Each clause has $k$ literal positions, each independently uniform among $x_{1},\ldots,x_{n},\neg x_{1},\ldots,\neg x_{n}$. The formula is the AND of these OR clauses. Sampling is with replacement: repeated literals, tautological clauses and repeated clauses are allowed.
--
--   The algorithm receives the entire explicit formula, with variable indices in binary, together with $n$. It must output one full assignment in $\{0,1\}^{n}$ satisfying every clause. It may report failure otherwise. The input is sampled without conditioning on satisfiability and without planting or revealing any assignment.
--
--   A density $\alpha$ is algorithmically attainable at width $k$ if there is a classical randomized algorithm $A$, with no advice depending on $n$, such that its running time is bounded by a polynomial in the explicit input length and $n$ on every input and random tape, and
--
--
--   $$
--   \Pr_{\Phi,A}[A(\Phi)\text{ outputs a satisfying assignment of }\Phi]\longrightarrow1
--   \quad\text{as }n\to\infty.
--   $$
--
--
--   The probability includes both the random formula and the algorithm's internal randomness. One fixed algorithm must work for all $n$ at the chosen $k,\alpha$. Its code, polynomial degree and constants may depend on those fixed parameters. They are not allowed to depend separately on each input length.
--
--   Let $\alpha_{\mathrm{alg}}(k)$ be the supremum of all such densities. Attainment at the supremum is not required. First take $n\to\infty$ at fixed $k,\alpha$; only then consider the asymptotic behavior as $k\to\infty$. Here $\ln$ is the natural logarithm. This is a leading-order asymptotic question, not a request for an exact critical density at a particular small $k$.
--
--   The target ranges over all randomized polynomial-time assignment-finding algorithms. It imposes no locality, stability, low-degree representation or restriction to a named heuristic. Deciding satisfiability without producing an assignment, satisfying only most clauses, or proving a barrier for a restricted algorithm family is a different guarantee.
--
--   Prove the displayed asymptotic equality, or refute it. The known algorithm gives the lower bound $1-o_{k}(1)$ on the ratio, so the missing positive direction is the matching upper bound for all polynomial-time algorithms. A refutation must change the limiting leading-order behavior along arbitrarily large widths; an improvement confined to one fixed small width or a lower-order term does not suffice.
-- source:
--   TCS-4876, Algorithmic threshold for random k-SAT, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4876. Kızıldağ, Eren C. Sharp Thresholds for the Overlap Gap Property: Ising p-Spin Glass and Random k-SAT, Section 1.2, PDF page 4: literal-with-replacement distribution and conjectured algorithmic threshold; Section 1.3 distinguishes the overlap-gap results. https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.48. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RandomSAT.lean (TCS500.Full.D.randomSatThreshold).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS4876 :
    TCS500.Full.D.randomSatThreshold := by sorry
