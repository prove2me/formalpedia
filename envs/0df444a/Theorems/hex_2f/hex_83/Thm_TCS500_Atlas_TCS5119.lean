-- Prove2me | Theorems.hex_2f.hex_83.Thm_TCS500_Atlas_TCS5119
-- name    : TCS500.Atlas.TCS5119
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:59.912702+00:00
-- url     : https://prove2.me/theorems/2f833a9f-b5a2-5885-a872-52c063b863d3
-- title:
--   Sample-optimal Gaussian graphical model learning in polynomial time (TCS-5119)
-- statement:
--   Can general Gaussian conditional-independence graphs be learned in uniform polynomial time using, up to a universal constant factor, the information-theoretically optimal number of independent observations? For integers $p\ge2$, $1\le d\le p-1$, $r\ge2$, and rational $0<\kappa<1$, let $\mathcal G(p,d,\kappa)$ be the Gaussian family defined below and let $m^*(p,d,\kappa,r)$ be its minimax sample count for exact graph recovery with failure probability at most $2^{-r}$, allowing unrestricted measurable estimators. Is there one uniform randomized algorithm $A$ and constants $C,B,a\ge1$ such that, for every parameter choice and every $P\in\mathcal G(p,d,\kappa)$, $A(p,d,\kappa,r)$ returns its exact graph with probability at least $1-2^{-r}$, draws at most $\lceil C m^*(p,d,\kappa,r)\rceil$ independent samples, and uses at most
--
--   $$
--   B\bigl(p+d+\lceil\kappa^{-1}\rceil+r+L\bigr)^a
--   $$
--
--    real-arithmetic operations, including sample loading and output, where $L$ is the binary encoding length of $\kappa$? The exponent and constants must be independent of every parameter and of the unknown distribution. This retains the general sample-optimal computational question from the source’s conclusion; bounded-degree recovery is already treated there. The minimax definition does not presume that the commonly quoted $d\log p/\kappa^2$ sample scale is sharp in all joint parameter regimes.
--
--   A member $P$ of $\mathcal G(p,d,\kappa)$ is $N(\mu,\Sigma)$, where $\mu\in\mathbb R^p$ is arbitrary, $\Sigma$ is a real symmetric positive definite $p\times p$ covariance matrix, and $\Theta=\Sigma^{-1}$ is its precision matrix. Its undirected graph has vertices $[p]=\{1,\ldots,p\}$ and an edge $\{i,j\}$, for $i\ne j$, exactly when $\Theta_{ij}\ne0$. Every vertex has at most $d$ neighbors, and every edge satisfies
--
--   $$
--   \frac{|\Theta_{ij}|}{\sqrt{\Theta_{ii}\Theta_{jj}}}\ge\kappa.
--   $$
--
--    This normalized precision entry is the magnitude of the corresponding partial correlation. For an empty graph the edge condition holds vacuously. The parameters are upper and lower promises, not assertions that degree equals $d$ or minimum strength equals $\kappa$. No eigenvalue, condition-number, variance, sign-pattern, incoherence, faithfulness, treewidth or walk-summability restriction is imposed. The learner is not given $\mu,\Sigma,\Theta$, or a graph representation.
--
--   An observation is an entire vector $X\in\mathbb R^p$ drawn from $P$; observations are independent and identically distributed. The graph-recovery loss is zero exactly when all off-diagonal zero/nonzero decisions are correct, and one otherwise. Estimating covariance entries to a numerical tolerance is a different task. The probability in the guarantee includes the observations and internal randomness. The public failure tolerance is $2^{-r}$; allowing all integers $r\ge2$ keeps confidence variable. The graph output is its $p\times p$ symmetric binary adjacency matrix with zero diagonal.
--
--   For a fixed $(p,d,\kappa,r)$, define $m^*$ as the least nonnegative integer $m$ for which some Borel-measurable randomized estimator from $(\mathbb R^p)^m$ to the finite set of labeled undirected graphs satisfies
--
--   $$
--   \inf_{P\in\mathcal G(p,d,\kappa)}\Pr_{X_1,\ldots,X_m\sim P}[\widehat G(X_1,\ldots,X_m)=G(P)]\ge1-2^{-r}.
--   $$
--
--    Randomization is an independent infinite fair-bit sequence, and the estimator must be measurable jointly in data and that sequence. It may depend arbitrarily on the four public parameters and has no computation bound; this defines an information benchmark, not a computational oracle. If the set of such sample counts were empty, set $m^*=+\infty$; known finite sample upper bounds exclude that case for this family. The target algorithm receives neither $m^*$ nor an optimal estimator. Its sample limit must hold on every possible observation and coin history, even if it adaptively decides when to stop. Padding an early stop with unused observations makes comparison with fixed-size estimators unambiguous.
--
--   Computation uses an explicitly chosen standard exact-real arithmetic convention. One finite uniform register program has rational constants in its code, discrete control and fair random bits. Copying, $+,-,\times,\div$, comparison, branching and each control or output operation cost one unit; any division must be guarded at a zero denominator. Loading one observed vector costs $p$ units. The algorithm outputs only finite bits for the adjacency matrix. It has no access to conditional samples, a Markov transition trajectory, matrix entries of the unknown distribution, exact expectations, optimization oracles, arbitrary real advice, floor/digit extraction, or an oracle deciding general real-number properties. The positive integers $p,d,r$ are public unary inputs and $\kappa$ is supplied by positive coprime binary numerator and denominator, with total bit length $L$. Reading and translating these inputs are counted. The displayed worst-case operation bound applies to all sample and random-bit histories, not just in expectation.
--
--   This convention makes the source’s continuous-observation computational question precise without asserting equivalence to finite-bit Gaussian data. Exact Gaussian coordinates are generally not finite binary strings; the source does not prescribe a rounding budget. In particular, allowing arbitrary condition numbers in the distribution is material to numerical implementation. Any finite-precision result, or computational hardness assumption in another machine model, needs a justified relation to this arithmetic convention before it resolves the displayed proposition. Polynomial time means a single fixed exponent for variable $d$; $p^{O(d)}$ is insufficient. Sample optimality means a universal multiplicative factor, with no suppressed dependence on $d,\kappa,r$ or logarithmic loss.
--
--   Give a Lean proof of the existence proposition or its full negation. An affirmative result must supply one uniform algorithm and constants, prove exact graph recovery over the entire promised Gaussian family, prove the universal constant-factor comparison with the defined information-theoretic minimum, and verify worst-case sample and arithmetic-time bounds. A negative result must rule out every such learner and constants on some allowed parameters or distribution. A conditional computational obstruction remains conditional unless its hypothesis is also proved. A $p^{O(d)}$ method, a result only for a fixed degree, a polynomial-time method using more than a universal-factor sample overhead, or a theorem with extra spectral/sign assumptions does not suffice. Neither does learning from a Glauber trajectory establish the independent-observation guarantee. A closed form for $m^*$ is useful but is not assumed in advance; any claimed closed form must be proved uniformly in its stated regime. The answer is an exact yes/no theorem, not a numerical estimate of a covariance matrix.
-- source:
--   TCS-5119, Sample-optimal Gaussian graphical model learning in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5119. Sidhant Misra; Marc Vuffray; Andrey Y. Lokhov Information Theoretic Optimal Learning of Gaussian Graphical Models, COLT 2020, PMLR 125:2888–2909; equations (1)–(3), p. 4 caveat on jointly growing degree and shrinking edge strength, Theorem 1, and §4 final computational question https://proceedings.mlr.press/v125/misra20a.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/GaussianAdaptive.lean (Atlas500.B.Extended.optimalGaussianGraph).

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic

theorem TCS500.Atlas.TCS5119 :
    Atlas500.B.Extended.optimalGaussianGraph := by sorry
