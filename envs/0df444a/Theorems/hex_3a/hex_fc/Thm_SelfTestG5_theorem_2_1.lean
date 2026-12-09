-- Prove2me | Theorems.hex_3a.hex_fc.Thm_SelfTestG5_theorem_2_1
-- name    : SelfTestG5.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:09.070652+00:00
-- url     : https://prove2.me/theorems/3afc1c48-fe1f-52c4-8824-194787bd167c
-- title:
--   Theorem 2.1 (Robustness of the state) — $d_{\mathrm{ext}}(\rho,\psi_\star)\le\min\{1,2^{21}\sqrt\varepsilon\}$ whenever $\omega(G_5;\rho,M,N)\ge1-\varepsilon$
-- statement:
--   For every finite-dimensional quantum strategy $(\rho,M,N)$ for $G_5$ (mixed state $\rho$ on $H_A\otimes H_B$, local POVMs, any local dimensions) and every $0\le\varepsilon\le1$: if $\omega(G_5;\rho,M,N)\ge1-\varepsilon$, then
--
--   $$d_{\mathrm{ext}}(\rho,\psi_\star)\le\min\{1,\ 2^{21}\sqrt\varepsilon\}.$$
--
--   Here $d_{\mathrm{ext}}=\sqrt{1-\Xi}$ with $\Xi$ the optimal squared fidelity with $|\psi_\star\rangle$ under local channels to $\mathbb C^5$ (2.4). The constant is $2^{21}=2\,097\,152$ (the text layer prints it as "221").
--
--   Differences from the source:
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`: arbitrary finite index types, density matrix, one POVM per question; $p=\mathrm{Re}\,\mathrm{Tr}[\rho(M\otimes N)]$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; the trace is real for positive operators
--   - encoding: $\Xi$ a maximum over local quantum channels → supremum over finite Kraus families (`WildeQIT.QChannel`); reason: Choi–Kraus: these are all CPTP maps; the paper notes the maximum is attained, so max = sup
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Theorem 2.1, p. 3

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Theorem 2.1 (Robustness of the state)** (arXiv:2609.24349v1, p. 3). For every
finite-dimensional quantum strategy for `G5` (mixed state `ρ`, local POVMs `M`, `N`, any local
dimensions) and `0 ≤ ε ≤ 1`, if `ω(G5; ρ, M, N) ≥ 1 − ε` then
`d_ext(ρ, ψ⋆) ≤ min {1, 2^21 √ε}`. -/
theorem theorem_2_1 (S : SelfTestG5.QPR.Strategy G5) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hω : 1 - ε ≤ S.winProbability) :
    dExt S.state.matrix ≤ min 1 (2 ^ 21 * Real.sqrt ε) := by sorry

end SelfTestG5
