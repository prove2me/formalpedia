-- Prove2me | Theorems.hex_30.hex_59.Thm_AmortChanDiv_proposition_21
-- name    : AmortChanDiv.proposition_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:20.231475+00:00
-- url     : https://prove2.me/theorems/3059d877-63bc-5ab5-a6b4-ce694036e8e3
-- title:
--   Proposition 21 — upper bound on the symmetric exponent $\xi_n$
-- statement:
--   For quantum channels $N,M$, $p\in(0,1)$ and $n\ge1$: $\xi_n(p,N,M)\le\min\{\widetilde D^{\mathcal A}_{1/2}(N\|M),D_{\max}(N\|M),D_{\max}(M\|N)\}-\frac1n\log[p(1-p)]$ (153).
--
--   Differences from the source:
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 21, p. 28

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

/-- **Proposition 21** (p. 28). For `p ∈ (0,1)` and `n ≥ 1`,
`ξ_n(p,N,M) ≤ min{D̃^A_{1/2}(N‖M), D_max(N‖M), D_max(M‖N)} − (1/n) log₂[p(1−p)]` (153). -/
theorem proposition_21 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    chernN p n N M ≤
      min (amortD (sandF (1 / 2)) N M) (min (chanD dmaxF N M) (chanD dmaxF M N)) -
        (((1 / n * Real.logb 2 (p * (1 - p)) : ℝ)) : EReal) := by sorry

end AmortChanDiv
