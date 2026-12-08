-- Prove2me | Theorems.hex_34.hex_2e.Thm_TCS500_Atlas_TCS6595
-- name    : TCS500.Atlas.TCS6595
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.527277+00:00
-- url     : https://prove2.me/theorems/342ec197-4b4c-5517-8e50-f36aab17afb5
-- title:
--   Strong Exponential Time Hypothesis (TCS-6595)
-- statement:
--   For every real $\varepsilon\in(0,1)$, does there exist an integer $q\ge3$ such that no q-SAT decider A has a bound $t_A(F)\le C\,2^{(1-\varepsilon)n(F)}(N(F)+1)^d$ for every valid q-CNF formula F, for any fixed integers $C\ge1,d\ge0$? The width $q$ may depend on $\varepsilon$ but is fixed independently of the input. Equivalently, is $\lim_{q\to\infty}s_q=1$? This is the deterministic Strong Exponential Time Hypothesis.
--
--   Use the shared [bounded-width CNF encoding and rate $s_q$](https://vaclavrozhon.github.io/atlas/definitions.html#sat-encoding). The exponential term uses the number of distinct variables $n(F)$. The polynomial factor uses the full input length $N(F)$, including every repeated clause. The decider may depend on the fixed width $q$.
--
--   The sequence $s_q$ is nondecreasing: a decider for width q+1 also decides the width-q restriction after checking its syntax. Since every $s_q\le1$, its limit exists. The quantified statement says that no fixed positive saving from the exponent 1 works for all fixed widths. Its negation is that there exists one real $\varepsilon\in(0,1)$ such that for each integer $q\ge3$ there are a q-SAT decider $A_q$ and constants $C_q,d_q$ with $t_{A_q}(F)\le C_q2^{(1-\varepsilon)n(F)}(N(F)+1)^{d_q}$ for every q-CNF formula F. The algorithm and polynomial factor may depend on q and the selected $\varepsilon$. There is no added requirement of one algorithm receiving q as an input, nor of an effective procedure generating $A_q$ from q. Each individual machine is uniform over its formula inputs. Infima need not be attained; the equivalence uses the available slack between a limit below 1 and 1.
--
--   Give a complete Lean-checked proof or refutation of the displayed deterministic all-width proposition, equivalently a proof that $\lim_{q\to\infty}s_q=1$ or that this limit is strictly below 1. A refutation must establish one positive exponential saving valid at every fixed width, with the algorithm and polynomial factors allowed to depend on that width. A positive answer must exclude such a shared saving. Improvement at finitely many widths, a randomized algorithm, or a lower bound only under another unproved hypothesis does not by itself meet this criterion. The target is a yes/no assertion about the limit, not its numerical approximation.
-- source:
--   TCS-6595, Strong Exponential Time Hypothesis, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6595. Russell Impagliazzo; Ramamohan Paturi On the Complexity of k-SAT, JCSS 62(2), 367–375; online 21 January 2001; pp. 367–369 define the rates and study their limit. The precise SETH assertion used here is Conjecture 14.2 of the 2015 textbook. https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturi_2001_jcss.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/SAT/BenchmarkSAT.lean (TCS500.SAT.RawSETH).

import Definitions.hex_0c.hex_83.Def_TCS500_Atlas_BoundedWidthSAT
open TCS500.SAT

theorem TCS500.Atlas.TCS6595 :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ q : Nat, 3 ≤ q ∧ ¬ RawInTime q (1-ε) := by sorry
