-- Prove2me | Theorems.hex_30.hex_25.Thm_TCS500_Atlas_TCS0488
-- name    : TCS500.Atlas.TCS0488
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:47.17529+00:00
-- url     : https://prove2.me/theorems/302530ab-0673-5c69-a46a-f459141b527e
-- title:
--   Computability of entropic query-size bounds (TCS-0488)
-- statement:
--   Is the logarithmic entropic query-size bound uniformly computable? More precisely, does a single deterministic Turing machine, given any finite set of degree constraints $\mathcal D=\{(X_i,Y_i,b_i):1\leq i\leq k\}$ on $[n]$ with nonnegative rational logarithmic budgets, and any $m\in\mathbb N$, halt and output either $+\infty$ when $E(\mathcal D)=+\infty$, or a rational $q$ satisfying $|q-E(\mathcal D)|\leq 2^{-m}$ when
--
--
--   $$
--   E(\mathcal D)=\sup\{h([n]):h\in\overline{\Gamma_n^*},\ h(Y_i)-h(X_i)\leq b_i\ (1\leq i\leq k)\}<+\infty?
--   $$
--
--
--   Here $\overline{\Gamma_n^*}$ is the closure of the discrete entropy region defined below; $n$ is part of the input.
--
--   Let $n\geq1$, $[n]=\{1,\ldots,n\}$, and $2^{[n]}$ be its set of subsets. Given jointly distributed discrete random variables $Z_1,\ldots,Z_n$, each with a finite alphabet, their entropy vector is the real set function
--
--
--   $$
--   h(S)=H(Z_S)=-\sum_z\Pr[Z_S=z]\log_2\Pr[Z_S=z],\qquad h(\varnothing)=0,
--   $$
--
--
--   where $Z_S$ is the tuple with indices in $S$, and $0\log_2 0=0$. Alphabets and real joint probabilities are unrestricted. The set of all such vectors is $\Gamma_n^*$. Its closure $\overline{\Gamma_n^*}$ in the finite-dimensional Euclidean space of subset coordinates consists of all limits of sequences of entropy vectors and is the almost-entropic cone. Neither alphabet sizes nor convergence rates are input bounds. Continuous differential entropy is not used.
--
--   A degree constraint is a triple $(X,Y,b)$, where $X\subseteq Y\subseteq[n]$ and $b\in\mathbb Q_{\geq0}$. It bounds the conditional entropy $h(Y)-h(X)$. The case $X=\varnothing$ gives a cardinality-type constraint, and $b=0$ gives a functional dependency. Equal sets, repeated triples and an empty list are permitted. The all-zero entropy vector is always feasible, so the supremum is in $[0,+\infty]$. The optimization is over the closed almost-entropic cone, not just the nonclosed set of entropy vectors satisfying the constraints exactly; this distinction matters on faces defined by zero budgets.
--
--   For a database interpretation, a full conjunctive query returns the natural join of finite relations: an output tuple assigns all variables and its projection onto each relation's columns is present in that relation. There are no duplicate output tuples and no existentially projected variables. A bound of $N$ on the number of extensions from columns $X$ to columns $Y$ gives the entropy budget $b=\log_2 N$. Drawing a join tuple uniformly makes its full entropy the logarithm of the join size. The quantity $2^{E(\mathcal D)}$ is the information-theoretic upper bound; the question asks to compute its logarithm, rather than to enumerate joins or compute the exact maximum size of a finite database instance.
--
--   The finite encoding used here writes $n$ and the list length in unary, every subset as an $n$-bit mask, and each rational budget as a nonnegative binary numerator and a positive binary denominator, with delimiters. The precision $m$ is given in unary. This is an explicit rational logarithmic-budget version of the source's numerical problem, with no real-number oracle. At the level of computability it also covers positive integer degree bounds supplied as $N$: cone homogeneity handles rational budgets by scaling them to integer logarithms, while positive values $\log_2 N$ can be bracketed multiplicatively by rational numbers, keeping zero budgets exactly zero. This equivalence concerns computability, not polynomial-time equivalence of the two encodings.
--
--   Unbounded inputs are included. They can be recognized by starting with $S=\varnothing$ and repeatedly adjoining $Y_i$ whenever $X_i\subseteq S$. The optimum is finite exactly when the resulting closure is $[n]$. In that case conditional-entropy inequalities and subadditivity supply an explicit finite upper bound. If some variables remain outside, let them all share an arbitrarily high-entropy random variable and make the other variables constant; every constraint is satisfied while the objective is unbounded. Thus recognizing infinity is not the unknown part of the problem.
--
--   The machine must halt on every valid input, with a finite binary rational output in the bounded case; malformed strings may be rejected. There is no time or space bound, no advice, oracle, fixed dimension or randomness. Accuracy is absolute in base-two entropy units. In particular the machine must achieve error at most $1/100$, by taking $m=7$, and also every finer requested accuracy. A one-sided sequence of estimates without a computable error guarantee does not suffice.
--
--   Give a complete mathematically correct proof checked in Lean that the displayed uniform machine exists, or that it does not. An affirmative proof must provide an effective procedure and prove termination and the requested two-sided absolute error for every finite dimension, rational degree-constraint list and precision, including zero budgets and the stated infinity convention. A negative proof must establish noncomputability of this particular functional, not merely undecidability of a different entropy-region membership or information-inequality problem. An exact symbolic formula is unnecessary, while a computable value for each separately fixed input without one uniform procedure is insufficient. There are no unproved complexity assumptions in the target.
-- source:
--   TCS-0488, Computability of entropic query-size bounds, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0488. Phokion G. Kolaitis; Andrej E. Romashchenko; Milan Studený; Dan Suciu; Tobias A. Boege (editors); question attributed to Hung Ngo Algorithmic Aspects of Information Theory (Dagstuhl Seminar 22301), July 2022 seminar, report published 3 February 2023; §3.12 p. 191 and §4 Question 7.1 p. 202. https://doi.org/10.4230/DagRep.12.7.180. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/EntropyLogic.lean (TCS500.Full.D.entropicBound).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS0488 :
    TCS500.Full.D.entropicBound := by sorry
