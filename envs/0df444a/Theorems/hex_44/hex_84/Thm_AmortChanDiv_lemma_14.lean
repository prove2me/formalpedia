-- Prove2me | Theorems.hex_44.hex_84.Thm_AmortChanDiv_lemma_14
-- name    : AmortChanDiv.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:53.302907+00:00
-- url     : https://prove2.me/theorems/4484a17f-7fca-5abe-9052-8fe359bf63e3
-- title:
--   Lemma 14 — meta-converse: $\mathbf D(p\|q)\le n\,\mathbf D^{\mathcal A}(N\|M)$
-- statement:
--   For every faithful generalized divergence, every $n\ge1$ and every adaptive $n$-use strategy of Section III.A, with $p=\operatorname{Tr}[Q\rho_{R_nB_n}]$ and $q=\operatorname{Tr}[Q\tau_{R_nB_n}]$: $\mathbf D(\zeta(p)\|\zeta(q))\le n\,\mathbf D^{\mathcal A}(N\|M)$ (106), where $\zeta(p)=p|0\rangle\langle0|+(1-p)|1\rangle\langle1|$ (107).
--
--   Differences from the source:
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 14, p. 20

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

/-- **Lemma 14** (Meta-converse, p. 20). For every faithful generalized divergence and every
adaptive `n`-use strategy, `D(ζ(p)‖ζ(q)) ≤ n · D^A(N‖M)` (106)-(107), where `p` and `q` are the
probabilities of the outcome `Q` under `N` and `M`. -/
theorem lemma_14 [Nonempty a] (D : DivFamily) (hD : IsGenDiv D) (hF : IsFaithful D)
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (hn : 1 ≤ n) (S : AdaptiveStrategy a b n) :
    D (Fin 2) (binState (probQ S N)) (binState (probQ S M)) ≤ (n : EReal) * amortD D N M := by sorry

end AmortChanDiv
