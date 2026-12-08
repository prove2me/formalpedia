-- Prove2me | Theorems.hex_09.hex_b5.Thm_TCS500_Atlas_TCS7293
-- name    : TCS500.Atlas.TCS7293
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:06.172477+00:00
-- url     : https://prove2.me/theorems/09b5acb3-061f-5e75-a604-1b3b231f0a55
-- title:
--   Distribution-free improper learning of two unrestricted halfspaces (TCS-7293)
-- statement:
--   Is there a single randomized learner that, for every distribution $D$ on $\{0,1\}^n$, every target $f$ expressible as the intersection of two integer-weight halfspaces of total description length at most a supplied bound $B$, and every rational $0<\varepsilon<1/2$, uses only independent labeled examples from $D$ to output a Boolean circuit $H$ with $\Pr_{x\sim D}[H(x)\ne f(x)]\le\varepsilon$ with probability at least $2/3$, in time polynomial in $n+B+\lceil1/\varepsilon\rceil+\operatorname{len}(\varepsilon)$?
--
--   A halfspace is $h(x)=1$ exactly when $\sum_{i} w_{i} x_{i}\ge \theta$, with $w_i,\theta\in\mathbb{Z}$ in signed binary; equality is positive. The target f is the conjunction of two such predicates. Its description length is the bit length of a list of both weight vectors and thresholds, using self-delimiting binary integers. The learner receives n and B in unary and a rational $\varepsilon$ with $0<\varepsilon <1/2$ in binary. It is promised that f has at least one such description of length at most B, but receives neither that description nor its weights. An example oracle returns independent pairs $(x,f(x))$ with x sampled from an arbitrary fixed distribution D on $\{0,1\}^{n}$. The learner receives only these labeled examples and its own independent fair coins. Each oracle call costs at least $n+1$ steps to receive its bits; all further work is charged in Turing-machine bit steps. Membership queries, advice and descriptions or probability evaluations of D are absent. There must be a fixed polynomial P such that on every random tape the running time, and hence sample count and output length, are bounded by $P(n+B+\lceil1/\varepsilon\rceil+\operatorname{len}(\varepsilon))$. Output a deterministic Boolean circuit $H:\{0,1\}^{n}\to \{0,1\}$ in the explicit $\mathrm{AND}/\mathrm{OR}/\mathrm{NOT}$ basis. The success condition is $\Pr_{\mathrm{samples,coins}}[\Pr_{x\sim D}[H(x)\ne f(x)]\le\varepsilon]\ge2/3$, uniformly over $n,B,\varepsilon ,D$ and every promised f. Circuit evaluation costs polynomial time in its output encoding. The hypothesis need not be an intersection of halfspaces. Encoding an arbitrary deterministic polynomial-time evaluator by its Boolean circuit preserves this unrestricted efficient-output convention.
--
--   Provide a Lean proof constructing and bounding a learner under all the stated quantifiers, or a Lean proof that none exists. Proper-learning hardness and statistical-query lower bounds do not exclude all allowed learners. A margin promise, a restricted input distribution or membership queries would change the problem.
-- source:
--   TCS-7293, Distribution-free improper learning of two unrestricted halfspaces, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7293. Alexander A. Sherstov The Intersection of Two Halfspaces Has High Threshold Degree, Background on improper learning of intersections of halfspaces; compare the original proposal’s broader learning source. https://web.cs.ucla.edu/~sherstov/pdf/hshs.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs7293).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS7293 :
    Atlas500.B.tcs7293 := by sorry
