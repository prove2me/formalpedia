-- Prove2me | Theorems.hex_26.hex_7e.Thm_ThermalShadow_lemma_2
-- name    : ThermalShadow.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:33.795475+00:00
-- url     : https://prove2.me/theorems/267e1d01-9e8b-5bd0-8874-9e113b213769
-- title:
--   Lemma 2 — $\lceil2/w\rceil$ repetitions on $S\ge(3.9+2\varepsilon)\ln(2/\delta)/\varepsilon^2$ copies give an unbiased $\varepsilon$-accurate estimate, and each copy stays $\rho$
-- statement:
--   Let $\rho$ be a full-rank state and $A$ Hermitian with $\|A\|\le1$. Let $w\in(0,1]$ and let $\{K_+,K_0,K_-\}$ be a channel as in Lemma 1: a $\rho$-detailed-balanced $w$-weak measurement channel for $A$ with coefficients $(1,0,-1)$ and $\|K_+^\dagger K_++K_-^\dagger K_-\|\le\tfrac2{\sqrt3}w$. Let $\varepsilon,\delta\in(0,\tfrac12)$ and let $S$ be an integer with $S\ge(3.9+2\varepsilon)\ln(2/\delta)/\varepsilon^2$.
--
--   Apply the channel $k=\lceil2/w\rceil$ times to each of $S$ independent copies of $\rho$; the outcomes on a copy follow the sequential Born-rule law. Let $O=(s^{(1)}+\dots+s^{(S)})/S$ with $s=(a_1+\dots+a_k)/k$ and $a=\pm1/w$ on $\pm$, $0$ on $0$. Then:
--   1. $\mathbb E[O]=\operatorname{Tr}[\rho A]$;
--   2. $\Pr[|O-\operatorname{Tr}[\rho A]|\le\varepsilon]\ge1-\delta$;
--   3. marginalizing all outcomes, each copy remains $\rho$: $\sum_oK_{o_k}\cdots K_{o_1}\rho K_{o_1}^\dagger\cdots K_{o_k}^\dagger=\rho$.
--
--   Differences from the source:
--   - reading: a channel as in Lemma 1 (w unrestricted) → w ∈ (0, 1]; reason: Lemma 4 and Corollary 2, which the proof applies, assume w ∈ (0, 1]
--   - generalization: we can estimate Tr[ρA] (without bias) … by applying the channel ⌈2/w⌉ times per sample → the proof's estimator O (the mean over copies of the per-copy means of estimator (3)) is unbiased and ε-accurate with probability ≥ 1 − δ; reason: a concrete estimator with these properties implies the existential statement
--   - encoding: Consider … a Hamiltonian H → no Hamiltonian; ρ is any full-rank state; reason: H plays no role in the statement or its proof
--   - generalization: an n-qubit system (dimension 2^n) → any finite index type ι (nonempty where the statement needs it); reason: the proof never uses the tensor-product structure; ι = {0,1}^n is the printed case
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 2, p. 10

import Mathlib
import Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel

/-!
# Lemma 2 — estimating one observable through a `ρ`-detailed-balanced measurement channel

Chen, Gilyén, arXiv:2603.16845v2, Lemma 2, p. 10 (proof p. 11).

**Setting.**
* `ρ` is a full-rank state and `A` a Hermitian observable with `‖A‖ ≤ 1`.
* `w ∈ (0, 1]`.
* `{K₊, K₀, K₋}` is a channel as in Lemma 1: a `ρ`-detailed-balanced `w`-weak measurement channel
  for `A` (Definition 1) with coefficients `(1, 0, −1)` and `‖K₊†K₊ + K₋†K₋‖ ≤ (2/√3) w`.
* `ε, δ ∈ (0, ½)`, and `S` is any integer with `S ≥ (3.9 + 2ε) ln(2/δ)/ε²`.

**Procedure.** The perfect channel is applied `k = ⌈2/w⌉` times to each of `S` independent copies
of `ρ`. The outcomes on one copy follow the sequential Born-rule law. The estimate is
`O = (s⁽¹⁾ + ⋯ + s⁽ˢ⁾)/S`, where `s = (a₁ + ⋯ + a_k)/k` and `a = ±1/w` on `±`, `0` on `0`
(estimator (3)).

**Conclusions.**
1. `O` is unbiased: `E[O] = Tr[ρA]`.
2. `|O − Tr[ρA]| ≤ ε` with probability at least `1 − δ`.
3. Marginalizing all outcomes leaves each copy in the state `ρ`: `∑_o K_{o_k} ⋯ K_{o_1} ρ (⋯)† = ρ`.
-/

namespace ThermalShadow

open Matrix

/-- **Lemma 2** (arXiv:2603.16845v2, p. 10). -/
theorem lemma_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ A : Matrix ι ι ℂ) (w : ℝ)
    (K : Outcome3 → Matrix ι ι ℂ) (hρ : IsFullRank ρ) (hA : A.IsHermitian) (hAn : opNorm A ≤ 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hK : IsWeakMeasChannel ρ A w (2 / Real.sqrt 3 * w) K lam3)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (S : ℕ) (hS : (3.9 + 2 * ε) * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    (∑ o : Fin S → Fin ⌈2 / w⌉₊ → Outcome3, repeatArrayProb ρ K o * arrayMean w o =
        expect ρ A) ∧
    (1 - δ ≤ ∑ o : Fin S → Fin ⌈2 / w⌉₊ → Outcome3,
        if |arrayMean w o - expect ρ A| ≤ ε then repeatArrayProb ρ K o else 0) ∧
    (∑ o : Fin ⌈2 / w⌉₊ → Outcome3, seqPost ρ (fun _ => K) o = ρ) := by sorry

end ThermalShadow
