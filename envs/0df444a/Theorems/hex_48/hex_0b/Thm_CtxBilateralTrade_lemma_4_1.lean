-- Prove2me | Theorems.hex_48.hex_0b.Thm_CtxBilateralTrade_lemma_4_1
-- name    : CtxBilateralTrade.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:50.81757+00:00
-- url     : https://prove2.me/theorems/480bb584-795d-50ba-838d-c963a830a61b
-- title:
--   Lemma 4.1 (Balanced Prices) — a balanced price cuts the Steiner potential at scale z_i by 3/4
-- statement:
--   Let $K\subseteq\mathbb R^d$ be nonempty, compact and convex, $x\in\mathbb B$, $i\in\mathbb Z$ the largest integer with $\mathrm{width}(K,x)\le2^{-i}$ (i.e. $2^{-i-1}<\mathrm{width}(K,x)\le2^{-i}$), $z=z_i=2^{-i}/(8d)$ and $p\in\mathbb R$. (1) If $\mathrm{Vol}(\{v\in K+z\mathbb B:\langle v,x\rangle\le p\})=\tfrac12\mathrm{Vol}(K+z\mathbb B)$ (seller-balanced price, Eq. (1)), then $\mathrm{Vol}(K'+z\mathbb B)\le\tfrac34\mathrm{Vol}(K+z\mathbb B)$ for both $K'=K\cap\{\langle v,x\rangle\le p\}$ (acceptance) and $K'=K\cap\{\langle v,x\rangle\ge p\}$ (refusal). (2) The same holds if $\mathrm{Vol}(\{v\in K+z\mathbb B:\langle v,x\rangle\ge p\})=\tfrac12\mathrm{Vol}(K+z\mathbb B)$ (buyer-balanced price, Eq. (2)).
--
--   Differences from the source:
--   - generalization: the confidence region S_t (resp. B_t) of Algorithm 1 at a seller- (buyer-) dominating step, with the update after the observed bit → any nonempty compact convex region K (resp. S, B), any context x ∈ 𝔹 and the step's data given as hypotheses; reason: S_t and B_t are nonempty compact convex (p. 7; they contain s, b), in the dominating case the max width of Algorithm 1 line 4 is the dominating region's width, and the update is one of the two cuts; the Lean statement specializes to the source's two clauses (K = S_t with Eq. (1), K = B_t with Eq. (2)), each for both feedback outcomes
--   - encoding: i_t the largest integer i with width ≤ 2^{−i} → hypotheses width K x ≤ 2^{−i} and 2^{−(i+1)} < width K x; reason: equivalent for positive width; the source's index exists only when the width is positive
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 4.1, p. 10 (PDF p. 11); restated p. 25 (PDF p. 26)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 4.1 (Balanced Prices), p. 10, in geometric form. Let `K` be a
nonempty compact convex region (the dominating agent's confidence region `S_t` or `B_t`), `x` a
nonzero context in `𝔹`, `i` the index of Algorithm 1 (the largest integer with
`width(K, x) ≤ 2^{-i}`), and `z = z_i = 2^{-i}/(8d)`.
(1) If `p` is the seller-balanced price, `Vol({v ∈ K + z𝔹 | ⟨v, x⟩ ≤ p}) = ½ Vol(K + z𝔹)`, then both
possible updates (acceptance `K ∩ {⟨v, x⟩ ≤ p}` and refusal `K ∩ {⟨v, x⟩ ≥ p}`) have Steiner
potential at scale `z` at most `¾ Vol(K + z𝔹)`.
(2) The same holds for the buyer-balanced price, `Vol({v ∈ K + z𝔹 | ⟨v, x⟩ ≥ p}) = ½ Vol(K + z𝔹)`. -/
theorem lemma_4_1 {d : ℕ} (K : Set (Euc d)) (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d) (i : ℤ)
    (hi_le : width K x ≤ (2 : ℝ) ^ (-i)) (hi_gt : (2 : ℝ) ^ (-(i + 1)) < width K x)
    (z : ℝ) (hz : z = (2 : ℝ) ^ (-i) / (8 * (d : ℝ))) (p : ℝ) :
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ p} =
        ENNReal.ofReal (1 / 2) * steiner K z →
      steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ p} z ≤ ENNReal.ofReal (3 / 4) * steiner K z ∧
      steiner {v | v ∈ K ∧ p ≤ ⟪v, x⟫} z ≤ ENNReal.ofReal (3 / 4) * steiner K z) ∧
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ p ≤ ⟪v, x⟫} =
        ENNReal.ofReal (1 / 2) * steiner K z →
      steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ p} z ≤ ENNReal.ofReal (3 / 4) * steiner K z ∧
      steiner {v | v ∈ K ∧ p ≤ ⟪v, x⟫} z ≤ ENNReal.ofReal (3 / 4) * steiner K z) := by sorry

end CtxBilateralTrade
