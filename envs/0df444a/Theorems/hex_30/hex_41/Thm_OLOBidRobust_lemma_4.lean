-- Prove2me | Theorems.hex_30.hex_41.Thm_OLOBidRobust_lemma_4
-- name    : OLOBidRobust.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:01.877954+00:00
-- url     : https://prove2.me/theorems/304171ac-7b16-5a18-a03d-930d064f4878
-- title:
--   Lemma 4 — stability of u and Rev in ‖F − F'‖∞ (constants 4, 2, 1) and in ‖q − q'‖₁ (constants 2, 1) (corrected: closing bar of the last bound)
-- statement:
--   Lemma 4. Let $K\ge1$, $0<\varepsilon\le1/K$, $d\in\Delta_{K+1}$, and $F,F'$ the CDFs of two distributions over $[0,1]$, $\|F-F'\|_\infty=\sup_{x\in[0,1]}|F(x)-F'(x)|$.
--   1. For every non-decreasing left-continuous $s$: $|u(s\mid F,d)-u(s\mid F',d)|\le4\|F-F'\|_\infty$ and $|\mathrm{Rev}(s\mid F,d)-\mathrm{Rev}(s\mid F',d)|\le2\|F-F'\|_\infty$.
--   2. For all $q,q'\in Q$: $|u(q\mid F,d)-u(q\mid F',d)|\le\|F-F'\|_\infty$, $|u(q\mid F,d)-u(q'\mid F,d)|\le2\|q-q'\|_1$ and $|\mathrm{Rev}(q\mid d)-\mathrm{Rev}(q'\mid d)|\le\|q-q'\|_1$.
--
--   Differences from the source:
--   - correction: |Rev(q | d) − Rev(q' | d) ≤ ‖q − q'‖_1 (the absolute value's closing bar is missing, p. 16) → |RevQ ε q d − RevQ ε q' d| ≤ ∑_j |q_j − q'_j|; reason: typo: the proof on p. 27 (PDF 29) proves |Rev(q | d) − Rev(q' | d)| ≤ ‖q − q'‖_1
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: a bidding strategy s : [0,1] → {b_0, …, b_K}, non-decreasing and left-continuous → s : ℝ → Fin (K+1) (the bid index) with IsMonoLC: measurable on ℝ, MonotoneOn on [0,1], v ↦ b_{s v} left-continuous at every v ∈ (0,1]; reason: values outside [0,1] are irrelevant (the value distribution lives on [0,1]); measurability only fixes them, and b_i = iε is strictly increasing so the index order is the bid order
--   - encoding: Q = Δ_{K+1} with coordinates q_1, …, q_{K+1}, q_j the probability of bid b_{j−1}; d ∈ Δ_{K+1} indexed 0..K → q : Fin (K+1) → ℝ in stdSimplex, Lean coordinate m is the source's q_{m+1} (the probability of b_m); d : Fin (K+1) → ℝ in stdSimplex; reason: Lean convention; same objects
--   - encoding: ‖F − F'‖_∞ → supDist (cdf μ) (cdf μ') = ⨆ x ∈ [0,1], |F x − F' x|; reason: the supremum over the support [0,1]; bounded by 1
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Lemma 4, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Lemma 4, arXiv:2602.12253v2, p. 16 (PDF 18). Bids `b_i = i ε` with `K ≥ 1`, `0 < ε ≤ 1/K`;
`d ∈ Δ_{K+1}`; `μ, μ'` two distributions over `[0, 1]` with CDFs `F, F'` (not necessarily
continuous), `‖F − F'‖_∞ = sup_{x ∈ [0,1]} |F(x) − F'(x)|`.
1. For every non-decreasing left-continuous `s`: `|u(s | F, d) − u(s | F', d)| ≤ 4 ‖F − F'‖_∞` and
   `|Rev(s | F, d) − Rev(s | F', d)| ≤ 2 ‖F − F'‖_∞`.
2. For all `q, q' ∈ Q`: `|u(q | F, d) − u(q | F', d)| ≤ ‖F − F'‖_∞`,
   `|u(q | F, d) − u(q' | F, d)| ≤ 2 ‖q − q'‖_1` and `|Rev(q | d) − Rev(q' | d)| ≤ ‖q − q'‖_1`. -/
theorem lemma_4 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (d : Fin (K + 1) → ℝ) (hd : d ∈ stdSimplex ℝ (Fin (K + 1)))
    (μ μ' : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Icc 0 1) = 1) (hμ' : μ' (Icc 0 1) = 1) :
    (∀ s : Strategy K, IsMonoLC ε s →
      |uS μ ε s d - uS μ' ε s d| ≤ 4 * supDist (cdf μ) (cdf μ') ∧
      |RevS μ ε s d - RevS μ' ε s d| ≤ 2 * supDist (cdf μ) (cdf μ')) ∧
    (∀ q ∈ QSet K, ∀ q' ∈ QSet K,
      |uQ (cdf μ) ε q d - uQ (cdf μ') ε q d| ≤ supDist (cdf μ) (cdf μ') ∧
      |uQ (cdf μ) ε q d - uQ (cdf μ) ε q' d| ≤ 2 * ∑ j, |q j - q' j| ∧
      |RevQ ε q d - RevQ ε q' d| ≤ ∑ j, |q j - q' j|) := by sorry

end OLOBidRobust
