-- Prove2me | Theorems.hex_11.hex_de.Thm_ChaosAutobid_lemma_3_4
-- name    : ChaosAutobid.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:46.604212+00:00
-- url     : https://prove2.me/theorems/11deadd9-2fae-5ddf-b924-c8a822a55914
-- title:
--   Lemma 3.4 (corrected: m̄(0) ≥ a for a given a > 1) — continuous negation: an output autobidder whose multiplier follows the variation-of-constants formula
-- statement:
--   **Lemma 3.4** (continuous negation, corrected). For every parameter $\lambda \ge 1$ and every $a > 1$ there is an instance with an input autobidder $I$ and an output autobidder $O$ such that (a) the instance does not affect the input: $I$'s utility from it is $0$ whenever $m_I \in [1.1, 1.9]$ and $m_O \ge a$; (b) for every continuous input multiplier path $m : [0,\infty) \to [1.1, 1.9]$ and every $\bar m_0 \ge a$, the equation $d\bar m/dt = u_O(m(t), \bar m(t))$ has a solution on $[0,\infty)$ with $\bar m(0) = \bar m_0$; and (c) every such solution with $\bar m(0) \ge a$ satisfies
--   $$\bar m(t) = e^{-\lambda t}\int_0^t \lambda e^{\lambda\tau}(3 - m(\tau))\,d\tau + e^{-\lambda t}\bar m(0) \qquad \forall t \ge 0.$$
--
--   Differences from the source:
--   - correction: one instance, no condition on m̄(0) → for every a > 1 an instance (depending on a and λ) for which the formula holds whenever m̄(0) ≥ a; reason: false as printed for every instance. (i) m̄(0) ≤ 1: for a constant input m ≡ c the formula sends m̄ through [m̄(0), 3 − c) with velocity λ(3 − c − m̄), so u_O(c, ·) would have slope −λ there, but below 1 the output's utility is nondecreasing in its own multiplier (an item it starts to win is priced below its value; a continuum adds (1 − p)ρ(p) ≥ 0 for p < 1); concretely, in the paper's gadget with m̄(0) = 0.5 the output wins nothing and m̄ ≡ 0.5. (ii) m̄(0) just above 1: slope −λ on (1, 1 + δ) forces the reserve density λ/(p − 1) there, which is not integrable, so each instance fails from every m̄(0) in some interval (1, a_inst). The paper's gadget started at a′ = min(a, 1.1) (output value (3 − a′)λ, density λ/(p − 1) on [a′, ∞)) gives the output utility 3λ − λm − λm̄ for every m̄ ≥ a′, and m̄ never drops below a′. Excluded cases: m̄(0) ≤ 1, and for each instance the m̄(0) below its a; both fail for every instance
--   - reading: 'Let λ ≥ 1 be some parameter' (proof) → ∀ λ ≥ 1, ∃ an instance (`System 2`, input index 0, output index 1); reason: λ appears free in the printed formula and is a parameter of the construction; Lemma 3.5 lets λ grow
--   - reading: m(t) ∈ [1.1, 1.9] the multiplier of some autobidder; 'does not affect the evolution of m(t)' → m a continuous path in [1.1, 1.9] for t ≥ 0, taken as an exogenous input; the input's utility from the instance is 0 for all m_I ∈ [1.1, 1.9], m_O ≥ a; reason: a multiplier following (3) is differentiable, hence continuous; utilities add over separately sold items, so a zero contribution leaves the input's dynamics unchanged in any larger system
--   - reading: 'produces an autobidder whose multiplier evolves as' the formula → a solution of the output equation exists from every m̄(0) ≥ a, and every solution with m̄(0) ≥ a satisfies the formula; reason: that the output evolves as the formula includes that it evolves; the right-hand side of (3) is discontinuous in general, so without existence the conclusion could hold vacuously
--   - encoding: the evolution of m̄ under (3) → m̄ has derivative u_O(m(t), m̄(t)) within [0, ∞) at every t ≥ 0; reason: the solution notion of (3) for the output coordinate
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 3.4, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid

/-- **Lemma 3.4** (continuous negation, corrected) (arXiv:2602.09118v1, p. 11, PDF 13): for every
parameter `λ ≥ 1` and every lower bound `a > 1` for the output's initial multiplier there is an
instance with an input autobidder (index `0`) and an output autobidder (index `1`) such that

* the instance does not affect the input: the input's utility from it is `0` whenever
  `m ∈ [1.1, 1.9]` and `m̄ ≥ a`;
* for every continuous input multiplier path `m : [0, ∞) → [1.1, 1.9]` and every `m̄₀ ≥ a`, the
  equation `dm̄/dt = u_O(m(t), m̄(t))` has a solution on `[0, ∞)` with `m̄(0) = m̄₀`;
* every such solution `m̄` with `m̄(0) ≥ a` satisfies
  `m̄(t) = e^{−λt} ∫_0^t λ e^{λτ} (3 − m(τ)) dτ + e^{−λt} m̄(0)` for all `t ≥ 0`.

**Formalization Note** The page puts no condition on `m̄(0)` and gives one instance. For every
instance the formula fails from some `m̄(0) ≤ 1` (the output's utility is nondecreasing in `m̄` below
`1`, while the formula needs slope `−λ`) and from every `m̄(0)` close enough to `1` (slope `−λ` just
above `1` needs the non-integrable reserve density `λ/(p − 1)`), so the corrected statement lets the
instance depend on a lower bound `a > 1`. `λ ≥ 1` is the proof's "Let `λ ≥ 1`". The input path is
continuous, as the multiplier of an autobidder following (3) is. -/
theorem lemma_3_4 (lam : ℝ) (hlam : 1 ≤ lam) (a : ℝ) (ha : 1 < a) :
    ∃ S : System 2,
      (∀ mI ∈ Set.Icc (1.1 : ℝ) 1.9, ∀ mO : ℝ, a ≤ mO → S.utility ![mI, mO] 0 = 0) ∧
      ∀ m : ℝ → ℝ, ContinuousOn m (Set.Ici 0) →
        (∀ t, 0 ≤ t → m t ∈ Set.Icc (1.1 : ℝ) 1.9) →
        (∀ mbar₀ : ℝ, a ≤ mbar₀ → ∃ mbar : ℝ → ℝ, mbar 0 = mbar₀ ∧
          ∀ t, 0 ≤ t → HasDerivWithinAt mbar (S.utility ![m t, mbar t] 1) (Set.Ici 0) t) ∧
        ∀ mbar : ℝ → ℝ, a ≤ mbar 0 →
          (∀ t, 0 ≤ t → HasDerivWithinAt mbar (S.utility ![m t, mbar t] 1) (Set.Ici 0) t) →
          ∀ t, 0 ≤ t → mbar t =
            Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * mbar 0 := by sorry

end ChaosAutobid
