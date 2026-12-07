-- Prove2me | Theorems.hex_1f.hex_5d.Thm_UFThreshold_lemma_7
-- name    : UFThreshold.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:49.029889+00:00
-- url     : https://prove2.me/theorems/1f5dd3c1-8918-5443-ac1f-239e20e3e56d
-- title:
--   Lemma 7 — threshold for error clustering with explicit $p_{\mathrm{th}}$
-- statement:
--   Let $\Lambda,\Delta>0$, let $\xi\ge1$, and set
--
--   $$
--   b_k=\beta\lambda^{f(k+1)}+1,\qquad d_k=\gamma\lambda^{f(k)}-1, \tag{9}
--   $$
--
--   with $\lambda>1$, $\beta,\gamma>0$ and a monotonically increasing $f:\mathbb Z_{\ge0}\to\mathbb R_{\ge0}$ such that, for constants $c>0$ and $M$,
--
--   $$
--   \sum_{j=0}^{k-1}f(k-j)\,2^j\le c\cdot2^k+M\qquad\text{for all } k \tag{10'}
--   $$
--
--   (implied by the paper's (10), $\sum_{j<k}f(k-j)2^j=c\,2^k+o(2^k)$, with $M=0$), and such that Eq. (6) holds: $b_k\ge d_k>0$ and $d_{k+1}\ge 4d_k+3b_k$ for all $k\ge0$. Let
--
--   $$
--   p_{\mathrm{th}}=\frac{1}{\xi\Lambda\lambda^{c\Delta}\big(\beta+\frac{\gamma+\lambda^{-f(1)}}{2}\big)^{\Delta}}. \tag{12}
--   $$
--
--   Then there is a constant $C\ge0$ such that for every graph $G$ satisfying the locality condition (5) with $\Lambda,\Delta$, every physical rate $p\ge0$, every edge rate $0\le\tilde p\le\xi p$ (Eq. (4)), every random edge set $N$ of $G$ with $\mathbb P[N\supseteq S]\le\tilde p^{|S|}$, every $k\ge0$ and every edge $e$,
--
--   $$
--   \mathbb P[e\in\mathsf N_k]\le C\,(p/p_{\mathrm{th}})^{2^k}, \tag{11}
--   $$
--
--   that is, $p_k=O\big((p/p_{\mathrm{th}})^{2^k}\big)$.
--
--   The lemma turns Lemma 6 into a threshold statement for scale sequences that grow superexponentially, as the UF analysis needs.
--
--   Differences from the source:
--   - generalization: (10): Σ_{j<k} f(k−j)2^j = c·2^k + o(2^k) → Σ_{j<k} f(k−j)2^j ≤ c·2^k + M for some constant M; reason: since f ≥ 0, Σ_{j<k} f(k−j)2^j = 2^k Σ_{m=1}^{k} f(m)2^{−m} and the partial sums increase; (10) forces their limit to be c, so the sum is ≤ c·2^k and (10′) holds with M = 0. Lean also admits any c above the limit (the paper uses c = 3 for f(k) = k on p. 11, where the sum is 2^{k+1} − k − 2)
--   - reading: 'the constants are taken such that Eq. (6) holds' → b_k ≥ d_k > 0 and 4 d_k + 3 b_k ≤ d_{k+1} for all k ≥ 0; reason: Eq. (6) as stated in Lemma 6, for all k ≥ 0 (see Lemma 6: the k ≥ 1 form is false); with (9) and f monotone the sequences are increasing
--   - reading: p_k = O((p/p_th)^{2^k}) → ∃ C ≥ 0, chosen before the graph, for all graphs with locality (5) for Λ, Δ, all p ≥ 0, p̃ ≤ ξp, every random edge set of rate p̃, every k and e; reason: the constant of the proof, A^{-1} with A = Λ(β + (γ+λ^{−f(1)})/2)^Δ, depends only on Λ, Δ, β, γ, λ, f, c; the proof of Theorem 3 applies the lemma uniformly to the detector graphs of all distances d
--   - reading: the setting of Lemma 6 with Eq. (4) → explicit graph with locality (5), ξ ≥ 1, rate p̃ ≤ ξp; reason: the lemma's proof invokes Lemma 6 together with Eq. (4)
--   - encoding: f : Z≥0 → R≥0 monotonically increasing → f : ℕ → ℝ with 0 ≤ f k and Monotone f; reason: same functions
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Lemma 7, p. 7

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

open MeasureTheory

universe u

namespace UFThreshold

/-- Lemma 7 (arXiv:2602.20238v2, p. 7): let `b_k = β λ^{f(k+1)} + 1`, `d_k = γ λ^{f(k)} - 1` (9)
with `λ > 1`, `β, γ > 0`, `f ≥ 0` monotone with `Σ_{j<k} f(k-j) 2^j ≤ c 2^k + M` (implied by (10)
with `M = 0`), and the constants chosen so that Eq. (6) (`b_k ≥ d_k > 0`,
`d_{k+1} ≥ 4 d_k + 3 b_k`, all `k ≥ 0`) holds. Then there is a constant `C`, uniform over all
graphs with the locality condition (5) for `Λ, Δ`, such that for every physical rate `p`, every
edge rate `p̃ ≤ ξ p` (4), every random faulty-edge set of rate `p̃`, every level `k` and every
edge `e`, `P[e ∈ N_k] ≤ C (p/p_th)^{2^k}` with
`p_th = 1 / (ξ Λ λ^{cΔ} (β + (γ + λ^{-f(1)})/2)^Δ)` (11)-(12). -/
theorem lemma_7 (Λ Δ : ℝ) (hΛ : 0 < Λ) (hΔ : 0 < Δ) (ξ : ℝ) (hξ : 1 ≤ ξ)
    (β γ lam : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 1 < lam)
    (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k) (hfm : Monotone f) (c M : ℝ) (hc : 0 < c)
    (hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k, f (k - j) * (2 : ℝ) ^ j ≤ c * 2 ^ k + M)
    (hdb : ∀ k : ℕ, 0 < γ * lam ^ f k - 1 ∧ γ * lam ^ f k - 1 ≤ β * lam ^ f (k + 1) + 1)
    (hscale : ∀ k : ℕ,
      4 * (γ * lam ^ f k - 1) + 3 * (β * lam ^ f (k + 1) + 1) ≤ γ * lam ^ f (k + 1) - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type u) (G : SimpleGraph V), LocalityBound G Λ Δ →
      ∀ (p pt : ℝ), 0 ≤ p → 0 ≤ pt → pt ≤ ξ * p →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Set G.edgeSet), HasEdgeRate G μ N pt →
      ∀ (k : ℕ) (e : G.edgeSet),
        μ {ω | e ∈ unclustered G (fun k => γ * lam ^ f k - 1) (fun k => β * lam ^ f (k + 1) + 1)
            (N ω) k} ≤
          ENNReal.ofReal (C * (p / (1 / (ξ * Λ * lam ^ (c * Δ) *
            (β + (γ + lam ^ (-f 1)) / 2) ^ Δ))) ^ (2 ^ k)) := by sorry

end UFThreshold
