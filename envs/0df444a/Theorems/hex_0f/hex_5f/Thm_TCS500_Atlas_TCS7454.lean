-- Prove2me | Theorems.hex_0f.hex_5f.Thm_TCS500_Atlas_TCS7454
-- name    : TCS500.Atlas.TCS7454
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:21.071276+00:00
-- url     : https://prove2.me/theorems/0f5ffa93-7811-5348-9af2-66923746cd9e
-- title:
--   Efficient split-state non-malleable codes approaching capacity (TCS-7454)
-- statement:
--   Do uniform polynomial-time two-share nonmalleable codes exist with k message bits, equal share length $\ell(k)$, negligible statistical error in k, and rate $k/(2\ell(k))$ tending to 1/2 as k tends to infinity, against all independent tampering functions on the two shares?
--
--   For each positive integer $k$, let $S_k=\{0,1\}^{\ell(k)}$. The randomized encoder $\operatorname{Enc}_k$ maps each $k$-bit message to a pair of shares $(L,R)\in S_k\times S_k$. The deterministic decoder $\operatorname{Dec}_k$ maps every such pair into $\{0,1\}^k\cup\{\bot\}$. The share length $\ell(k)$ is polynomially bounded and computable in polynomial time. Both algorithms are uniform and run in polynomial time in $k$ on every input and random tape. Honest decoding returns the message with probability one. The model provides no shared setup secret or computational hardness assumption.
--
--   There is one negligible function $\eta$ such that for every $k$ and every two deterministic maps $f,g:S_k\to S_k$, there is a distribution $D_{k,f,g}$ on $\{0,1\}^k\cup\{\bot,\mathsf{same}\}$ with the following property for every message $m$. Sample $(L,R)$ from $\operatorname{Enc}_k(m)$. The total variation distance between $\operatorname{Dec}_k(f(L),g(R))$ and the following simulated output is at most $\eta(k)$. Draw $d$ from $D_{k,f,g}$, return $m$ if $d=\mathsf{same}$, and return $d$ otherwise. The symbols $\bot$ and $\mathsf{same}$ are distinct and lie outside the message alphabet. The same distribution works for every $m$ and need not be efficiently samplable. For every real $c>0$, $\eta(k)<k^{-c}$ for all sufficiently large $k$.
--
--   Tampering maps may be computationally unbounded and know the public code but are fixed independently of the message and encoding randomness. Each sees only its own share; correlated choices of maps are covered by mixtures of deterministic pairs. The target is single-shot nonmalleability, not adaptive repeated tampering or leakage resilience. Rate counts both shares, and convergence to 1/2 is a single uniform family with $\ell(k)=k+o(k)$, not a claim about an unbounded-time existential code.
--
--   Give a complete Lean-checked uniform code family with perfect correctness, the statistical simulation property and the limiting rate, or prove that no such efficient family exists. Computational nonmalleability, bitwise tampering or more than two shares does not answer this information-theoretic two-share question.
-- source:
--   TCS-7454, Efficient split-state non-malleable codes approaching capacity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7454. Divesh Aggarwal; Yevgeniy Dodis; Shachar Lovett Non-malleable Codes from Additive Combinatorics, Definitions of split-state nonmalleable codes. https://cs.nyu.edu/~dodis/ps/nmc.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Crypto.lean (Atlas500.B.tcs7454).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS7454 :
    Atlas500.B.tcs7454 := by sorry
