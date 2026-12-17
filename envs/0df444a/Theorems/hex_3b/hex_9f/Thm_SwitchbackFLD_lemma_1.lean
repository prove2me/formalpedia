-- Prove2me | Theorems.hex_3b.hex_9f.Thm_SwitchbackFLD_lemma_1
-- name    : SwitchbackFLD.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:52:58.616705+00:00
-- url     : https://prove2.me/theorems/3b9f72e0-8c9d-5e67-afa8-b481a584d557
-- title:
--   Lemma 1 — in the perpetual experiment the buyer buys iff v ≥ p_t + B(p_t)
-- statement:
--   **Lemma 1 (Bias in the Limit).** Suppose Assumption 5 holds. Take any switchback design with prices $p(i)\ge0$ (sorted decreasingly) and probabilities $q_i>0$ summing to $1$. Take a buyer with value $v\ge0$, patience $\gamma\in[0,1)$ and any post-experiment belief. In the limit $\delta=0$ (prices i.i.d. $\sim q$ forever), at every ongoing experimental history the buyer accepts the current price $p_t$ if and only if
--   $$v\ \ge\ p_t+B(p_t),\qquad B(p)=\frac{\gamma}{1-\gamma}Q(p)E(p)=\frac{\gamma}{1-\gamma}\mathbb E[(p-P)^+].$$
--   The buyer plays the optimal strategy with the buy-when-indifferent tie rule.
--
--   Differences from the source:
--   - encoding: patience γ ∈ [0,1] (p. 9) → γ ∈ [0,1); reason: B(p) = γ/(1−γ)·… is undefined at γ = 1 and the Bellman operator is a contraction only for γ < 1 (p. 11); the condition only excludes the undefined case
--   - encoding: B(p) = γ/(1−γ) Q(p)E(p) with E(p) = E[p − P | P ≤ p] → B(p) = γ/(1−γ) Σ_i q_i (p − p(i))^+; reason: Q(p)E(p) = E[(p − P)^+] (p. 15); the product form needs no convention when Q(p) = 0
--   - encoding: value v ∈ [0, V] → v ≥ 0; reason: V is an arbitrary model constant and does not enter the lemma, so both describe the same buyers
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Lemma 1, p. 16

import Mathlib
import Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel

namespace SwitchbackFLD

/-- **Lemma 1** (Bias in the Limit) (Wu, Johari, Syrgkanis and Weintraub, Switchback Price
Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Lemma 1, p. 16). Suppose
Assumption 5 holds. In the limit `δ = 0` (the perpetual experiment: prices i.i.d. `∼ q` forever),
the buyer accepts the price `p_t` at period `t` if and only if `v ≥ p_t + B(p_t)`, where
`B(p) = γ/(1−γ) Q(p) E(p)` is the option value of waiting.

**Formalization Note.** The switchback design has `K + 1` prices `S i ∈ [0, ∞)` sorted
decreasingly with probabilities `q i > 0` summing to `1` (p. 13). The buyer has value `v ≥ 0`,
patience `γ ∈ [0,1)` (at `γ = 1` the factor `γ/(1−γ)` is undefined) and an arbitrary
post-experiment belief `b`, which plays no role at `δ = 0`. `expHist S ι` is the ongoing
experimental history whose period-`j+1` price is `S (ι j)`; its last entry is the current price
`p_t = S (ι (last n))`. `Buys` is the optimal strategy with the buy-when-indifferent tie rule
(p. 11), and `optionValue` is `B` written as `γ/(1−γ) E[(p − P)^+]` (`= γ/(1−γ) Q(p)E(p)`, p. 15). -/
theorem lemma_1 {K : ℕ} (S q : Fin (K + 1) → ℝ) (hS : ∀ i, 0 ≤ S i) (hSanti : StrictAnti S)
    (hq : ∀ i, 0 < q i) (hqsum : ∑ i, q i = 1) (v γ : ℝ) (hv : 0 ≤ v) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (b : PostBelief) {n : ℕ} (ι : Fin (n + 1) → Fin (K + 1)) :
    Buys S q 0 v γ b (expHist S ι) ↔
      S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) ≤ v := by sorry

end SwitchbackFLD
