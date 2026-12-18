-- Prove2me | Theorems.hex_2d.hex_e6.Thm_OLOBidRobust_theorem_2
-- name    : OLOBidRobust.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:46.736874+00:00
-- url     : https://prove2.me/theorems/2de69143-c95b-5aa0-9fe4-3f420ec54e21
-- title:
--   Theorem 2 — revenue ≤ Myer(F)·T + linearized regret against the all-0 strategy ≤ Myer(F)·T + LRegret(A | F)
-- statement:
--   Theorem 2 (Linearized Regret bounds Strategic Robustness). Let $K\ge1$, $0<\varepsilon\le1/K$, $b_i=i\varepsilon$, $F$ the CDF of a value distribution on $[0,1]$, $T\in\mathbb N$, and let the competing bids $(h_1,\dots,h_T)$ have any distribution. For every online learning algorithm producing non-decreasing left-continuous strategies $A_t$ with bidding quantiles $p_t\in P$ ($p_{t,j}=\mathbb P_{v\sim F}(A_t(v)\ge b_j)$):
--   $\sum_t\mathbb E[\mathrm{Rev}(A_t,h_t)]\le\mathrm{Myer}(F)\,T+\sum_t\mathbb E[\langle\nabla u(p_t\mid F,h_t),0-p_t\rangle]\le\mathrm{Myer}(F)\,T+\mathrm{LRegret}(A\mid F)$,
--   where $[\nabla u(p\mid F,b_i)]_j$ is $0$ for $j<i$, $F^-(1-p_i)-b_i$ for $j=i$, $-\varepsilon$ for $j>i$, and $\mathrm{LRegret}(A\mid F)=\sup_{p\in P}\sum_t\mathbb E[\langle\nabla u(p_t\mid F,h_t),p-p_t\rangle]$.
--
--   Differences from the source:
--   - generalization: the standing absolutely continuous F (p. 5, footnote 2) → any distribution μ on [0,1]; reason: the proof uses only Myer(F) ≥ r(1 − F(r)) in the limit r ↑ F⁻(1 − p_i), which holds for every F with Myer as a supremum; absolutely continuous distributions are a special case
--   - encoding: Myer(F) = max_{r ∈ [0,1]} r(1 − F(r)) (p. 6) → Myer F = sSup {r(1 − F r) | r ∈ [0,1]}; reason: the set is nonempty and bounded; the supremum is the maximum whenever F is continuous (the source's standing assumption), and it is what the proof of Theorem 2 needs for distributions with atoms
--   - reading: the expectation 'over the randomness in h_t' (pp. 6, 9) → a probability vector mu ∈ Δ on the finite set {b_0, …, b_K}^T of competing-bid sequences, E[X] = ∑_hs mu(hs) X(hs), with the strategy of round t a function A t hs of the realised sequence; reason: nature's (possibly adaptive) choice of h_t induces some law of the sequence; supremum over strategies is kept outside the expectation as in (2) and (4)
--   - generalization: A_t is chosen from the information before round t → A t hs may depend on the whole realised sequence hs; reason: the bound is proved round by round for every (A_t, h_t); non-anticipating algorithms are a special case
--   - generalization: T a positive integer → T : ℕ (T = 0 allowed); reason: at T = 0 every sum is 0 and the claim is trivial; T ≥ 1 is a special case
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: a bidding strategy s : [0,1] → {b_0, …, b_K}, non-decreasing and left-continuous → s : ℝ → Fin (K+1) (the bid index) with IsMonoLC: measurable on ℝ, MonotoneOn on [0,1], v ↦ b_{s v} left-continuous at every v ∈ (0,1]; reason: values outside [0,1] are irrelevant (the value distribution lives on [0,1]); measurability only fixes them, and b_i = iε is strictly increasing so the index order is the bid order
--   - encoding: P ⊆ [0,1]^K with coordinates p_1, …, p_K and constants p_0 = 1, p_{K+1} = 0 → p : Fin K → ℝ, Lean coordinate k is the source's p_{k+1}; pExt p j is the source's p_j for every j : ℕ; reason: Lean convention; same objects
--   - encoding: ∇u(p | F, h) (p. 9) → gradP F ε p i, defined by the printed coordinate formula; reason: the paper computes ∂u/∂p_j by that formula; F⁻ may jump, so it is defined by the formula rather than as a derivative
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Theorem 2, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Theorem 2 (Linearized Regret bounds Strategic Robustness), arXiv:2602.12253v2, p. 9 (PDF 11).
Bids `b_i = i ε` with `K ≥ 1`, `0 < ε ≤ 1/K`; `μ` a value distribution on `[0, 1]` with CDF `F`
(any CDF on `[0,1]`); `mu` a probability distribution of the competing-bid sequence
`(h_1, …, h_T)`; strategies `A t hs` that are non-decreasing and left-continuous (and may depend on
the realised sequence) with bidding quantiles `p_t = (P(A_t(v) ≥ b_j))_{j ∈ [K]} ∈ P`. Then
`∑_t E[Rev(A_t, h_t)] ≤ Myer(F) T + ∑_t E[⟨∇u(p_t | F, h_t), 0 − p_t⟩] ≤ Myer(F) T + LRegret(A | F)`. -/
theorem theorem_2 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (T : ℕ) (mu : (Fin T → Fin (K + 1)) → ℝ) (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1)))
    (A : Fin T → (Fin T → Fin (K + 1)) → Strategy K) (hA : ∀ t hs, IsMonoLC ε (A t hs)) :
    totalRev μ ε mu A ≤ Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) ∧
    Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) ≤
      Myer (cdf μ) * T + LRegret (cdf μ) ε mu (fun t hs => pS μ (A t hs)) := by sorry

end OLOBidRobust
