-- Prove2me | Theorems.hex_34.hex_bf.Thm_UnanimousConsent_lemma_2
-- name    : UnanimousConsent.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:04.573487+00:00
-- url     : https://prove2.me/theorems/34bf049c-ed5f-5fce-9388-02960435fc81
-- title:
--   Lemma 2 (corrected: p > 0 for the no-threshold clause of (c)) — (p, µ) is induced iff p ≤ 1 − G(θ_µ); threshold at equality, interval below
-- statement:
--   **Lemma 2.** For $\mu\in[E[\theta],1]$, let $\theta_\mu$ be the only value that satisfies $E[\theta\mid\theta\ge\theta_\mu]=\mu$.
--   (a) The pair $(p,\mu)$ can be induced by a deterministic binary test if and only if $p\le1-G(\theta_\mu)$.
--   (b) If $p=1-G(\theta_\mu)$, then the pair $(p,\mu)$ can only be induced by a threshold test (up to difference of a zero-measured set).
--   (c) If $p<1-G(\theta_\mu)$, then the pair $(p,\mu)$ cannot be induced by a threshold test. Instead, it can be induced by an interval test.
--
--   Formally, for $G$ a probability distribution on $\Theta$ with a density, $E[\theta]\le\mu\le1$, $\theta_\mu\in\Theta$ with $G([\theta_\mu,1])>0$ and $\int_{[\theta_\mu,1]}\theta\,dG=\mu\,G([\theta_\mu,1])$, and $0\le p\le1$: (a), (b) (the symmetric difference with $[\theta_\mu,1]$ is $G$-null) and (c) hold, except that the first clause of (c) (no threshold test induces $(p,\mu)$) is stated for $p>0$ only, where $G(\theta_\mu)=G((-\infty,\theta_\mu])$ and "$\Theta_1$ induces $(p,\mu)$" means $G(\Theta_1)=p$ and $\int_{\Theta_1}\theta\,dG=p\mu$.
--
--   Differences from the source:
--   - correction: (c) "(p, µ) cannot be induced by a threshold test" for every p < 1 − G(θ_µ), p ∈ [0, 1] → this clause for 0 < p only; (a), (b) and the interval clause of (c) for every p ∈ [0, 1]; reason: at p = 0 part (c) is false under footnote 32 (µ(∅) is any number): the threshold set Θ ∩ [2, ∞) = ∅ induces (0, µ), so "(0, µ) cannot be induced by a threshold test" fails (DISPROOF.md); the rest of the lemma holds at p = 0 and is stated there
--   - encoding: µ ∈ [E[θ], 1], θ_µ with E[θ | θ ≥ θ_µ] = µ → E[θ] ≤ µ ≤ 1 with the unnormalized tail condition; reason: at µ = 1 no θ_µ satisfies the hypotheses (G atomless), matching the paper, where θ_1 is undefined; no instance is excluded
--   - reading: "the only value" θ_µ with E[θ | θ ≥ θ_µ] = µ → any θ_µ ∈ Θ with G([θ_µ, 1]) > 0 and ∫_{[θ_µ,1]} θ dG = µ G([θ_µ, 1]); reason: θ_µ is unique unless G has a gap; every solution gives the same G(θ_µ), so nothing is assumed
--   - encoding: conditional means, G(θ_µ) → unnormalized integrals ∫_{Θ₁} θ dG = pµ; the distribution function G((−∞, θ_µ]); reason: no division by zero; same pairs
--   - encoding: threshold and interval tests (Definition 3) → Θ ∩ [t, ∞) and Θ ∩ [a, b] with a < b; reason: Definition 3 note and footnote 24
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Lemma 2, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set

namespace UnanimousConsent

/-- **Lemma 2** (arXiv:2405.18521v3, p. 32). For `µ ∈ [E[θ], 1]`, let `θ_µ ∈ Θ` satisfy
`E[θ | θ ≥ θ_µ] = µ` (written `∫_{[θ_µ, 1]} θ dG = µ · G([θ_µ, 1])` with `G([θ_µ, 1]) > 0`; for an
atomless `G` no such `θ_µ` exists at `µ = 1`), and let `0 ≤ p ≤ 1`.
(a) The pair `(p, µ)` can be induced by a deterministic binary test iff `p ≤ 1 − G(θ_µ)`.
(b) If `p = 1 − G(θ_µ)`, every deterministic binary test inducing `(p, µ)` is the threshold test
`[θ_µ, 1]` up to a `G`-null set.
(c) If `p < 1 − G(θ_µ)`, some interval test induces `(p, µ)`, and, provided `p > 0`, no threshold
test does (corrected: at `p = 0` the empty threshold set induces `(0, µ)`, footnote 32).
Here `G(θ_µ) = G((−∞, θ_µ])` is the distribution function. -/
theorem lemma_2 (G : Measure ℝ) [IsProbabilityMeasure G] (hG : G stateSpaceᶜ = 0)
    (hGd : G ≪ volume) (μ θμ : ℝ) (hμ : priorMean G ≤ μ) (hμ1 : μ ≤ 1)
    (hθμ : θμ ∈ stateSpace) (hpos : 0 < G (Icc θμ 1))
    (htail : ∫ θ in Icc θμ 1, θ ∂G = μ * G.real (Icc θμ 1)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ Θ₁, InducesPair G Θ₁ p μ) ↔ p ≤ 1 - G.real (Iic θμ)) ∧
    (p = 1 - G.real (Iic θμ) →
      ∀ Θ₁, InducesPair G Θ₁ p μ → G (symmDiff Θ₁ (Icc θμ 1)) = 0) ∧
    (p < 1 - G.real (Iic θμ) →
      (0 < p → ∀ t : ℝ, ¬ InducesPair G (thresholdSet t) p μ) ∧
        ∃ a b : ℝ, a < b ∧ InducesPair G (intervalSet a b) p μ) := by sorry

end UnanimousConsent
