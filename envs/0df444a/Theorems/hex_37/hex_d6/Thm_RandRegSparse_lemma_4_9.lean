-- Prove2me | Theorems.hex_37.hex_d6.Thm_RandRegSparse_lemma_4_9
-- name    : RandRegSparse.lemma_4_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:44:45.972977+00:00
-- url     : https://prove2.me/theorems/37d662b5-5dab-5df9-8604-a1c211883d0e
-- title:
--   Lemma 4.9 — $G(n,d)[\mathrm{supp}(D)]$ converges locally in probability to the UGW tree with degree law $\mathrm{Bin}(d,p)$
-- statement:
--   Fix $p\in(0,1)$ and a constant degree $d$. Let $\tilde G_n=G_{n,d}[\mathrm{supp}(D)]$, where $D\sim\mathcal D_p$ and $G_{n,d}\sim G(n,d)$ are independent. Then $\tilde G_n$ converges locally in probability to the unimodular Galton–Watson tree with degree distribution $\mathrm{Bin}(d,p)$, in the following sense. For every finite rooted graph $(H,h)$, every radius $r\ge0$ and all $\eta,\theta>0$, there is $N$ such that for all $n\ge N$ with $nd$ even,
--   $$P_{G,D}\bigl\{|p_{\tilde G_n}(H)-\nu(B_r(o)\cong H)|>\eta\bigr\}\le\theta,$$
--   where $p_{\tilde G_n}(H)$ is the fraction of vertices of $\tilde G_n$ whose radius-$r$ ball is rooted-isomorphic to $(H,h)$, and $\nu$ is the law of the UGW tree with root offspring law $\mathrm{Bin}(d,p)$.
--
--   Differences from the source:
--   - encoding: local convergence in probability → the criterion of Lemma B.6 (p. 45) for every finite rooted graph and radius; reason: Lemma B.6 is the paper's characterization; infinite rooted test graphs have probability 0 on both sides
--   - encoding: convergence in probability as n → ∞ → ∀ η, θ > 0, ∃ N, ∀ n ≥ N with nd even: P ≤ θ, under the joint law of (G, D); reason: definition of convergence in probability; G(n,d) needs nd even; both G and D are random (p. 22)
--   - encoding: empirical frequency on V(G̃_n) → value 0 when supp(D) = ∅; reason: Lean division by zero; P{supp(D) = ∅} = qⁿ → 0, so the limit is unaffected
--   - encoding: configuration-model multigraph G → its simple graph AFIsingKS.toGraph M; reason: self-loops and multi-edges do not affect matchings (p. 16)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 4.9, p. 22

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Definitions.hex_71.hex_03.Def_RandRegSparse_LocalConvergence
import Definitions.hex_72.hex_a8.Def_RandRegSparse_Binomial

namespace RandRegSparse

/-- **Lemma 4.9** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma 4.9, p. 22). Let `G̃_n = G_{n,d}[supp(D)]` with `D ∼ D_p` and
`G_{n,d} ∼ G(n, d)` for a constant `d`. Then `G̃_n` converges locally in probability to the
unimodular Galton–Watson tree with degree distribution `Bin(d, p)`.

**Formalization Note.** Local convergence in probability is the criterion of Lemma B.6 (p. 45):
for every finite rooted graph `(H, h)` and radius `r ≥ 0`, the empirical frequency
`p_{G̃_n}(H) = ballFrac G̃_n r H h` converges in probability to `ν(B_r(o) ≅ H)`
(`ugwBallProb (binomPmf d p) r H h`), i.e. for all `η, θ > 0` eventually
`P{|p_{G̃_n}(H) − ν(B_r(o) ≅ H)| > η} ≤ θ`. The probability is the joint law of `(G, D)` (both are
random, `cmJointProb`); `n → ∞` along `nd` even. `G̃_n` is the induced graph of the simple graph
`toGraph M` on `supp(D)`; its frequency is `0` when `supp(D) = ∅`. -/
theorem lemma_4_9 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    ∀ (r m : ℕ) (H : SimpleGraph (Fin m)) (h : Fin m) (η : ℝ), 0 < η → ∀ θ : ℝ, 0 < θ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        cmJointProb n d p (fun M S =>
          η < |ballFrac ((AFIsingKS.toGraph M).induce (S : Set (Fin n))) r H h -
                ugwBallProb (binomPmf d p) r H h|) ≤ θ := by sorry

end RandRegSparse
