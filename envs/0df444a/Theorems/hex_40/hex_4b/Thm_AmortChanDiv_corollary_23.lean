-- Prove2me | Theorems.hex_40.hex_4b.Thm_AmortChanDiv_corollary_23
-- name    : AmortChanDiv.corollary_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:22.338482+00:00
-- url     : https://prove2.me/theorems/404bec12-7ade-58ee-8533-ad22e7c18ccd
-- title:
--   Corollary 23 — $\overline\xi(N,M)\le\min\{\widetilde D^{\mathcal A}_{1/2},D_{\max}(N\|M),D_{\max}(M\|N)\}$
-- statement:
--   For quantum channels $N,M$ and every prior $p\in(0,1)$: $\overline\xi(N,M)=\limsup_n\xi_n(p,N,M)\le\min\{\widetilde D^{\mathcal A}_{1/2}(N\|M),D_{\max}(N\|M),D_{\max}(M\|N)\}$ (163).
--
--   Differences from the source:
--   - reading: ξ̄(N,M) := limsup_n ξ_n(p,N,M) = limsup_n ξ_n(1/2,N,M) (38), p-independence quoted from [18, Theorem 12] → the bound for limsup_n ξ_n(p,N,M) for every p ∈ (0,1); reason: this is the left form of (38) for each admissible p; it contains the p = 1/2 form and needs no quoted result
--   - encoding: under-/over-barred asymptotic quantities (30), (32), (34), (37)-(38) → liminf / limsup over n (atTop) in EReal; reason: these are the definitions (30)-(38)
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Corollary 23, p. 29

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

/-- **Corollary 23** (p. 29). `ξ̄(N,M) = limsup_n ξ_n(p,N,M) ≤ min{D̃^A_{1/2}(N‖M), D_max(N‖M),
D_max(M‖N)}` (163), for every prior `p ∈ (0,1)` of (38). -/
theorem corollary_23 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    limsup (fun n => chernN p n N M) atTop ≤
      min (amortD (sandF (1 / 2)) N M) (min (chanD dmaxF N M) (chanD dmaxF M N)) := by sorry

end AmortChanDiv
