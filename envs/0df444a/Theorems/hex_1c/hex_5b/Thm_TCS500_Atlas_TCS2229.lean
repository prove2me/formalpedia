-- Prove2me | Theorems.hex_1c.hex_5b.Thm_TCS500_Atlas_TCS2229
-- name    : TCS500.Atlas.TCS2229
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:48:54.523392+00:00
-- url     : https://prove2.me/theorems/1c5b685b-9edb-53de-b097-a48eaa7ce646
-- title:
--   QMA versus \(\mathrm{QMA}(2)\) (TCS-2229)
-- statement:
--   Is $\mathrm{QMA}(2)=\mathrm{QMA}$ for ordinary uniform promise problems without an oracle? A QMA(2) verifier receives two polynomial-length quantum witnesses that are promised to be unentangled across the two witness registers, even on a no-instance. A QMA verifier receives one arbitrary polynomial-length quantum witness. The easy inclusion $\mathrm{QMA}\subseteq\mathrm{QMA}(2)$ follows by ignoring a second witness; the question is whether every QMA(2) promise problem is also in QMA under the definitions below.
--
--   A promise problem is an ordered pair $L=(L_{\mathrm{yes}},L_{\mathrm{no}})$ of disjoint subsets of $\{0,1\}^*$. There is no requirement on inputs outside their union. A verifier is specified by one deterministic classical Turing machine that, on a string $x$ of length $n$, outputs in time polynomial in $n$ the description of a quantum circuit $V_x$, its witness-register lengths and a designated output qubit. All register lengths and the number of gates are bounded by a polynomial depending on the verifier, not on $x$. Apart from its witness registers, the circuit starts with ancillary qubits in state $|0\rangle$. It uses the fixed gate set $\{H,T,\mathrm{CNOT}\}$, acting on specified qubits, where
--
--   $$
--   H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad T=\begin{pmatrix}1&0\\0&e^{i\pi/4}\end{pmatrix},
--   $$
--
--    and $\mathrm{CNOT}|a,b\rangle=|a,a\mathbin\oplus b\rangle$ for bits $a,b$; $\oplus$ is addition modulo two. The circuit accepts when its final computational-basis measurement of the output qubit is 1. Qubits are two-dimensional complex systems; an $m$-qubit pure state is a unit vector in $\mathbb C^{2^m}$, with computational basis $\{|z\rangle:z\in\{0,1\}^m\}$. A mixed state is a positive semidefinite, trace-one complex matrix on this space. For witness density matrix $\rho$, acceptance probability is
--
--   $$
--   \operatorname{Tr}\!\left[\Pi_1V_x\bigl(\rho\otimes |0\rangle\langle0|^{\otimes a}\bigr)V_x^\dagger\right],
--   $$
--
--    where $a$ is the number of ancillary qubits, $V_x^\dagger$ is the conjugate transpose, and $\Pi_1$ projects onto output-qubit value 1 and acts as identity on the other qubits. Positive semidefinite means $v^\dagger\rho v\ge0$ for every vector $v$; $\operatorname{Tr}$ is the sum of diagonal entries. Witnesses may depend arbitrarily on the whole input and need not be efficiently preparable. Circuit uniformity forbids advice depending only on input length, and neither model receives an oracle. The witness is sent once, before verification, with no further interaction. The stated finite universal gate set fixes an encoding; bounded-error classes permit the usual polynomial-overhead approximations of other effective universal gate sets. A different verifier and polynomial bound may be used for each promise problem.
--
--   The class $\mathrm{QMA}$, quantum Merlin–Arthur, consists of the promise problems with such a verifier and one polynomial-length quantum witness register for which both conditions hold: for every $x\in L_{\mathrm{yes}}$, some witness state is accepted with probability at least $2/3$; for every $x\in L_{\mathrm{no}}$, every witness state is accepted with probability at most $1/3$. The quantifiers apply to arbitrary mixed states, not merely the honestly intended state. Pure witnesses suffice for completeness by linearity of acceptance probability.
--
--   For $\mathrm{QMA}(2)$, the verifier instead has two witness registers, each of length bounded by a polynomial in the input length. For every yes-input there must exist density matrices $\rho$ and $\sigma$ on the respective registers such that the product state $\rho\otimes\sigma$ is accepted with probability at least $2/3$. For every no-input and every pair $\rho,\sigma$, the acceptance probability on $\rho\otimes\sigma$ is at most $1/3$. The two factors can each have arbitrary internal entanglement among their own qubits; the restriction concerns the division between the two registers. Equivalent soundness quantification allows every separable state $\sum_jp_j\rho_j\otimes\sigma_j$, where $p_j\ge0$ and $\sum_jp_j=1$, because acceptance is linear. The two witnesses need not be identical. Both may depend on the whole input and may be coordinated before they are sent, but their joint state at receipt must satisfy the indicated separability restriction. After receipt, the verifier may perform arbitrary allowed joint gates and create entanglement. It is not required to test separability of an arbitrary incoming state; separability is a promise on the states against which soundness is required. Neither class restricts amplitudes to be nonnegative or witness states to have short classical descriptions. Equality means equality of all disjoint promise pairs admitted by the two definitions.
--
--   Provide a complete Lean-checked proof of $\mathrm{QMA}(2)\subseteq\mathrm{QMA}$, or a complete Lean-checked proof that some promise problem lies in QMA(2) but outside QMA. An equality proof must supply sound single-witness verification for every eligible two-witness problem; merely concatenating the intended honest witnesses is insufficient because the single-witness verifier must also resist entangled dishonest states. A separation must exclude every ordinary uniform polynomial-time QMA verifier for the same promise pair. A quantum- or classical-oracle separation, a result about a restricted-amplitude class, or a state-generation task does not alone settle this decision-class comparison.
-- source:
--   TCS-2229, QMA versus \(\mathrm{QMA}(2)\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2229. Roozbeh Bassirian; Bill Fefferman; Kunal Marwaha Quantum Merlin-Arthur and Proofs Without Relative Phase, ITCS 2024, Article 9. Introduction and Section 1.2 discuss ordinary QMA(2); Section 6, Question 1, printed p. 9:17 explicitly asks its relation to QMA and states that the paper’s restricted-phase result does not answer it. https://doi.org/10.4230/LIPIcs.ITCS.2024.9. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs2229).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS2229 :
    Atlas500.B.tcs2229 := by sorry
