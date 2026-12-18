-- Prove2me | Theorems.hex_21.hex_00.Thm_DiffusionBanner_sampled_curve_price
-- name    : DiffusionBanner.sampled_curve_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:36.181483+00:00
-- url     : https://prove2.me/theorems/21005e99-2801-5841-96a4-ab4340cdee55
-- title:
--   Myerson prices from a sampled allocation curve are correct in expectation and truthful ex ante
-- statement:
--   Fix bidder $i$, the others' bids $b_{-i}$ and an allocation rule $x$. Let $X(\omega,z)$ be a sampled allocation curve on a probability space $(\Omega,P)$, jointly measurable in $(\omega,z)$, with $X(\omega,z)\in[0,1]$ for $z\ge0$ and mean $\mathbb E[X(\cdot,z)] = x_i(z,b_{-i})$ for every $z\ge0$; let $\hat p(\omega,b') = b'X(\omega,b') - \int_0^{b'}X(\omega,z)\,dz$ be its sampled Myerson price. Then
--
--   1. **(price in expectation)** for every bid $b'\ge0$, $\mathbb E[\hat p(\cdot,b')] = b'\,x_i(b',b_{-i}) - \int_0^{b'}x_i(z,b_{-i})\,dz = p_i(b',b_{-i})$, the price (7);
--   2. **(ex-ante incentives)** if $z\mapsto x_i(z,b_{-i})$ is monotone non-decreasing on $[0,\infty)$, then charging the sampled price keeps truthful bidding optimal ex ante: for every type $m\ge0$ and bid $b'\ge0$, $m\,x_i(m,b_{-i}) - \mathbb E[\hat p(\cdot,m)] \ge m\,x_i(b',b_{-i}) - \mathbb E[\hat p(\cdot,b')]$.
--
--   Differences from the source:
--   - reading: "a sampled curve (whose randomness is with respect to the randomness in running the diffusion process)" → a random curve X(ω, z) jointly measurable in (ω, z), with values in [0, 1] at own bids z ≥ 0 and mean x_i(z, b_{-i}); reason: a random curve is read as a measurable stochastic process; joint measurability makes ω ↦ ∫_0^{b'} X(ω, z) dz a random variable and lets expectation and integral be exchanged; it excludes only curves whose sampled price need not have an expectation
--   - reading: "we would get the desired price, in expectation, and therefore maintain the incentive properties ex ante" → (1) E[p̂(·, b')] = p_i(b', b_{-i}) for every b' ≥ 0, and (2) with the expected curve monotone, m·x_i(m, b_{-i}) − E[p̂(·, m)] ≥ m·x_i(b', b_{-i}) − E[p̂(·, b')]; reason: the ex-ante utility of a type-m bidder is the expected value m·x_i (goal, part (a)) minus the expected sampled price
--   - generalization: the expected alignment of the paper's allocation rule, others' bids in ℝ≥0 → an arbitrary real-valued allocation rule x and arbitrary real others' bids; reason: the argument uses only the mean identity and monotonicity of the mean; the paper's setting is an instance
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.5.1, p. 11 (also Section 1, p. 6)

import Mathlib
import Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism
import Definitions.hex_ed.hex_80.Def_DiffusionBanner_SampledPrice

namespace DiffusionBanner

open MeasureTheory Function

/-- **Myerson prices from a sampled allocation curve** (Sun, Huang, Zhu, Daras and Daskalakis,
*Diffusion Based Auctions for Multi-Winner Banner Ads*, arXiv:2610.14473v1, Section 3.5.1,
Myerson prices from a sampled allocation curve, p. 11; also p. 6).

Fix bidder `i` and the others' bids `b_{-i}`, and let `X(ω, z) ∈ [0, 1]` (`z ≥ 0`) be a sampled
allocation curve on a probability space `(Ω, P)` whose mean is the allocation curve:
`E[X(·, z)] = x_i(z, b_{-i})` for every own bid `z ≥ 0`. Then
(1) for every bid `b' ≥ 0` the sampled Myerson price `p̂(ω, b') = b'·X(ω, b') − ∫_0^{b'} X(ω, z) dz`
has expectation equal to the price (7): `E[p̂(·, b')] = p_i(b', b_{-i})`; and
(2) if `z ↦ x_i(z, b_{-i})` is monotone non-decreasing on `[0, ∞)`, charging the sampled price
keeps truthful bidding optimal ex ante: for every type `m ≥ 0` and bid `b' ≥ 0`,
`m·x_i(m, b_{-i}) − E[p̂(·, m)] ≥ m·x_i(b', b_{-i}) − E[p̂(·, b')]`.

**Formalization Note.**
* Joint measurability of `(ω, z) ↦ X(ω, z)` on `Ω × ℝ` is an added premise: the paper speaks only
  of "a sampled curve"; it is what makes `ω ↦ ∫_0^{b'} X(ω, z) dz` a random variable and lets the
  expectation and the integral be exchanged (Fubini). The sampled curve need not be monotone;
  only its mean is assumed monotone in (2).
* The allocation `x` is an arbitrary real-valued rule (in the paper, the expected alignment);
  `X` takes values in `[0, 1]` (an alignment) at nonnegative own bids, and is unconstrained at
  negative ones, which are never used.
* Per slice `(i, b_{-i})`; the others' bids are arbitrary reals (the paper's `ℝ≥0` is a special
  case). -/
theorem sampled_curve_price {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hXmeas : Measurable (uncurry X))
    (hX01 : ∀ ω z, 0 ≤ z → 0 ≤ X ω z ∧ X ω z ≤ 1)
    (hmean : ∀ z, 0 ≤ z → ∫ ω, X ω z ∂P = x (update b i z) i) :
    (∀ b' : ℝ, 0 ≤ b' → ∫ ω, sampledPrice X ω b' ∂P = myersonPayment x (update b i b') i) ∧
      (MonotoneOn (fun z => x (update b i z) i) (Set.Ici 0) →
        ∀ m : ℝ, 0 ≤ m → ∀ b' : ℝ, 0 ≤ b' →
          m * x (update b i b') i - ∫ ω, sampledPrice X ω b' ∂P ≤
            m * x (update b i m) i - ∫ ω, sampledPrice X ω m ∂P) := by sorry

end DiffusionBanner
