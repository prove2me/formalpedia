-- Prove2me | Theorems.hex_15.hex_41.Thm_TCS500_Atlas_TCS3906
-- name    : TCS500.Atlas.TCS3906
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:21.779458+00:00
-- url     : https://prove2.me/theorems/1541a961-33aa-5caa-a212-2ad9121fa14d
-- title:
--   Linear-in-state-count symmetric Markov-chain identity testing (TCS-3906)
-- statement:
--   Does there exist one uniform randomized tester and a universal constant $C>0$ that, for every integer $n\ge2$, rational $0<\varepsilon\le1/4$, and explicitly supplied symmetric reference transition matrix $Q$, tests an unknown symmetric chain $P$ using at most $\lceil Cn/\varepsilon\rceil$ observed transitions of one trajectory? For every starting state it must accept with probability at least $2/3$ when $P=Q$ and reject with probability at least $2/3$ when
--
--   $$
--   \Delta(P,Q)=1-\rho\!\left((\sqrt{P_{ij}Q_{ij}})_{i,j}\right)>\varepsilon.
--   $$
--
--    Here $\rho$ is spectral radius. The access model below permits neither resets nor a chosen starting state; reducible chains are included.
--
--   A chain on $[n]=\{1,\ldots,n\}$ has a transition matrix $P\in[0,1]^{n\times n}$ with $\sum_jP_{ij}=1$ for each $i$. Symmetry means $P_{ij}=P_{ji}$. Probabilities may be arbitrary real numbers, and zeros, holding probabilities and disconnected state spaces are allowed. For two such matrices set
--
--   $$
--   R(P,Q)_{ij}=\sqrt{P_{ij}Q_{ij}},\qquad \Delta(P,Q)=1-\rho(R(P,Q)),
--   $$
--
--    where $\rho$ is the spectral radius, the maximum absolute value of an eigenvalue. The square root is entrywise; it is not a matrix square root. The resulting discrepancy lies in $[0,1]$, but it need not be a metric. The tester receives $n$, rational $\varepsilon$, the complete reference matrix $Q$, and observations from one trajectory of an unknown symmetric matrix $P$. For every initial state $x\in[n]$, $X_0=x$ and
--
--   $$
--   \Pr[X_{t+1}=j\mid X_0,\ldots,X_t]=P_{X_t,j}.
--   $$
--
--    The tester sees $X_0$ without a transition cost; each subsequent observed transition costs one. It cannot choose the initial state, reset the chain, request a transition from an arbitrary state, or inspect entries of $P$. It may stop early, but it must stop within the claimed worst-case number of transitions. It accepts with probability at least $2/3$ if $P=Q$, and rejects with probability at least $2/3$ if $\Delta(P,Q)>\varepsilon$, for every starting state. No guarantee is imposed for other unequal pairs. Probabilities include both the Markov trajectory and independent internal fair random bits. Correctness for every fixed starting state also covers every starting distribution. The tester is one finite uniform program across all $n,\varepsilon,Q$, with integer and bit-string work storage and exact real registers holding the supplied entries of $Q$. It has rational constants, exact arithmetic $+,-,\times,\div$ with division by zero forbidden, nonnegative square root, and exact order/equality comparisons; it has no advice or other oracle. The integer and rational parameters use binary encodings. These conventions specify exact numerical access; no bit-time guarantee for arbitrary real input is being requested. Local computation, memory and access to the explicitly supplied $Q$ are uncharged, but every execution terminates. For each $n,\varepsilon$, let $M(n,\varepsilon)$ be the least integer $m$ attained as a worst-case transition bound by a uniform tester correct for every permitted parameter value, reference and unknown chain. The worst case includes every $Q,P$, starting state and execution. Set $M=+\infty$ if no finite bound exists. This is a worst-reference minimax quantity, rather than a reference-dependent hitting-time or mixing-time complexity. The full symmetric class in the original boxed problem is retained; irreducibility, aperiodicity and stationary initialization are not extra promises.
--
--   Prove in Lean that one tester with one universal $C$ achieves both guarantees with at most $\lceil Cn/\varepsilon\rceil$ transitions from every initial state, or refute that claim in the same single-trajectory model.
-- source:
--   TCS-3906, Linear-in-state-count symmetric Markov-chain identity testing, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-3906. Constantinos Daskalakis; Nishanth Dikkala; Nick Gravin Testing Symmetric Markov Chains From a Single Trajectory, COLT 2018, PMLR 75, 385–409. Checked full paper: Sections 1–3 for arbitrary start and spectral discrepancy; Section 4 boxed problem and Theorem 9; Theorem 10; Section 6 item 1, printed p. 14, for the optimal-complexity question and n/epsilon conjecture. https://proceedings.mlr.press/v75/daskalakis18a.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/ContinuousTests.lean (TCS500.Full.D.markovIdentity).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS3906 :
    TCS500.Full.D.markovIdentity := by sorry
