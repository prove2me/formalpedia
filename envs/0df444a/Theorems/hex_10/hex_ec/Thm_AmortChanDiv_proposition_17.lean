-- Prove2me | Theorems.hex_10.hex_ec.Thm_AmortChanDiv_proposition_17
-- name    : AmortChanDiv.proposition_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:35.781066+00:00
-- url     : https://prove2.me/theorems/10ec51f2-54e3-5c85-84c4-58802ed2fb89
-- title:
--   Proposition 17 — $\zeta_n\le D_{\max}(N\|M)+\frac1n\log\frac1{1-\varepsilon}$
-- statement:
--   For quantum channels $N,M$, $n\ge1$ and $\varepsilon\in[0,1)$: $\zeta_n(\varepsilon,N,M)\le D_{\max}(N\|M)+\frac1n\log\frac1{1-\varepsilon}$ (132).
--
--   Differences from the source:
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 17, p. 24

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 17** (p. 24). For `n ≥ 1` and `ε ∈ [0,1)`,
`ζ_n(ε,N,M) ≤ D_max(N‖M) + (1/n) log₂(1/(1−ε))` (132). -/
theorem proposition_17 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    zetaN ε n N M ≤ chanD dmaxF N M + (((1 / n * Real.logb 2 (1 / (1 - ε)) : ℝ)) : EReal) := by sorry

end AmortChanDiv
