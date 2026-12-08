-- Prove2me | Theorems.hex_0f.hex_99.Thm_EisertEntQIT_Negativity_proposition_2_1
-- name    : EisertEntQIT.Negativity.proposition_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:45.302777+00:00
-- url     : https://prove2.me/theorems/0f99216b-fd90-59b7-af06-e4747ed2ce1a
-- title:
--   Proposition 2.1 — the negativity $E_N(\sigma)=\|\sigma^{T_B}\|-1$ is an entanglement monotone
-- statement:
--   Let $\mathcal H=\mathbb C^m\otimes\mathbb C^n$ and, for $\sigma\in\mathcal S(\mathcal H)$, $E_N(\sigma)=\|\sigma^{T_B}\|-1$ with $\|\cdot\|$ the trace norm. Then $E_N$ is an entanglement monotone: (i) $E_N(\sigma)\ge0$ for every state and $E_N(\sigma)=0$ for every separable state; (ii) $E_N(\sum_ip_i\sigma_i)\le\sum_ip_iE_N(\sigma_i)$ for finitely many states and weights $p_i\ge0$ summing to $1$; (iii) for every state $\sigma$ and every local generalized measurement by Alice with Kraus operators $A_{i,j}\otimes\mathbb 1_B$, $\sum_i\sum_jA_{i,j}^\dagger A_{i,j}=\mathbb 1_A$, outcome probabilities $p_i=\operatorname{tr}\sum_j(A_{i,j}\otimes\mathbb 1)\sigma(A_{i,j}\otimes\mathbb 1)^\dagger$ and final states $\sigma_i$, $\sum_ip_iE_N(\sigma_i)\le E_N(\sigma)$; and the same for every local generalized measurement by Bob.
--
--   Differences from the source:
--   - generalization: $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ → $\mathbb C^m\otimes\mathbb C^n$ for arbitrary finite index types $m$, $n$; reason: equal local dimensions play no role in the claim; $m=n=\mathrm{Fin}\,N$ is the book's case.
--   - encoding: Kraus operators $A_{i,j}$, $j=1,2,\dots$ depending on $i$ → one finite Kraus index type for all outcomes; reason: padding with zero operators changes no $p_i$ and no $\sigma_i$, and in finite dimension every completely positive map $X\mapsto\sum_jA_{i,j}XA_{i,j}^\dagger$ has a finite Kraus representation; the book has finitely many outcomes $i=1,\dots,K$.
--   - encoding: final states $\sigma_i=X_i/p_i$ defined only for $p_i>0$ → term $p_i\,E_N(p_i^{-1}X_i)$, which is $0$ when $p_i=0$; reason: zero-probability outcomes do not occur and contribute nothing.
--   - reading: condition (iii) "if one of the parties … say, Alice" (the proof treats Alice) → stated for Alice and for Bob; reason: (iii) quantifies over a measurement by either party (§2.2.1, p. 21).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.1, p. 24

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
import Definitions.hex_0f.hex_8f.Def_EisertEntQIT_Negativity_negativity

set_option autoImplicit false

namespace EisertEntQIT.Negativity

/-- **Proposition 2.1** (Eisert, arXiv:quant-ph/0610253v1, p. 24). The negativity
`E_N(σ) = ‖σ^{T_B}‖ − 1` on `ℂ^m ⊗ ℂ^n` is an entanglement monotone: it is nonnegative on states,
vanishes on separable states, is convex, and does not increase on average under a local
generalized measurement by Alice or by Bob (conditions (i)–(iii) of §2.2.1). The book states it
for `m = n = N`. -/
theorem proposition_2_1 {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    IsEntanglementMonotone (negativity (m := m) (n := n)) := by sorry

end EisertEntQIT.Negativity
