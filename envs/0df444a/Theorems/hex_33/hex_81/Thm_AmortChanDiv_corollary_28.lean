-- Prove2me | Theorems.hex_33.hex_81.Thm_AmortChanDiv_corollary_28
-- name    : AmortChanDiv.corollary_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:31.598766+00:00
-- url     : https://prove2.me/theorems/338119f5-67d2-5014-8b60-cb51e23474a6
-- title:
--   Corollary 28 — strong Stein's lemma for classical-quantum channels: $\lim_n\zeta_n(\varepsilon)=\max_xD(\nu^x\|\mu^x)$
-- statement:
--   For classical-quantum channels (164)-(165) and every $\varepsilon\in(0,1)$: $\zeta(\varepsilon,N,M)=\lim_{n\to\infty}\zeta_n(\varepsilon,N,M)$ exists and equals $\max_xD(\nu^x\|\mu^x)$ (210), including the value $+\infty$ when some $\operatorname{supp}\nu^x\not\subseteq\operatorname{supp}\mu^x$.
--
--   Differences from the source:
--   - encoding: ζ(…) := lim_{n→∞} ζ_n(…), the limit asserted to exist → Tendsto (fun n => …) atTop (𝓝 value) in EReal; reason: asserts existence and value of the limit at once; +∞ included
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Corollary 28, p. 35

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

/-- **Corollary 28** (strong Stein's lemma for classical-quantum channels, p. 35). For every
`ε ∈ (0,1)`, `ζ(ε,N,M) = lim_n ζ_n(ε,N,M) = max_x D(ν^x‖μ^x)` (210). -/
theorem corollary_28 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n => zetaN ε n (cqChannel ν) (cqChannel μ)) atTop (𝓝 (⨆ i, relEnt (ν i) (μ i))) := by sorry

end AmortChanDiv
