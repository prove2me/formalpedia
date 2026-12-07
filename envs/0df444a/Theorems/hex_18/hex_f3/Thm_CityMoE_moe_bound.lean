-- Prove2me | Theorems.hex_18.hex_f3.Thm_CityMoE_moe_bound
-- name    : CityMoE.moe_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:50.288463+00:00
-- url     : https://prove2.me/theorems/18f3c23f-dc2f-5460-9d36-2feaca85aaeb
-- title:
--   Monogamy-of-entanglement game: winning probability at most $(1/2+1/(2\sqrt2))^n$
-- statement:
--   In the $n$-round BB84 monogamy-of-entanglement game, Alice holds $n$ qubits of a tripartite state $\rho_{ABC}$ (any finite-dimensional $B$, $C$, any mixed state). She picks a uniform basis string $\theta\in\{0,1\}^n$, measures her qubits in the bases $\theta$ to get $x$, and announces $\theta$. Bob and Charlie, who cannot communicate, each measure their own register with an arbitrary POVM depending on $\theta$, and win if both output $x$:
--   $$p_{\mathrm{win}}(S)=2^{-n}\sum_{\theta,x}\operatorname{tr}\bigl((|x^\theta\rangle\langle x^\theta|\otimes B^\theta_x\otimes C^\theta_x)\,\rho\bigr).$$
--
--   For every $n\in\mathbb{N}$ and every such strategy $S$,
--   $$p_{\mathrm{win}}(S)\;\le\;\Big(\frac12+\frac1{2\sqrt2}\Big)^{n}.$$
-- source:
--   Tomamichel–Fehr–Kaniewski–Wehner, A monogamy-of-entanglement game with applications to device-independent quantum cryptography, New J. Phys. 15 (2013), https://arxiv.org/abs/1210.4359, Theorem 3 (upper bound)

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

/-- **Monogamy-of-entanglement bound** (Tomamichel–Fehr–Kaniewski–Wehner 2013, Theorem 3).
Every strategy for the `n`-round BB84 monogamy game (arbitrary finite registers, mixed shared
state, general POVMs) wins with probability at most `(1/2 + 1/(2√2))^n`. -/
theorem moe_bound {n : ℕ} (S : Strategy n) (hS : S.IsValid) :
    S.winProb ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  sorry

end CityMoE
