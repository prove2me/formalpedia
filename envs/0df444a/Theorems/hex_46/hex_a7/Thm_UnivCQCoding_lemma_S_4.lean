-- Prove2me | Theorems.hex_46.hex_a7.Thm_UnivCQCoding_lemma_S_4
-- name    : UnivCQCoding.lemma_S_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:59.150793+00:00
-- url     : https://prove2.me/theorems/46a75533-6032-5434-ac19-475ad30f44c9
-- title:
--   Lemma S.4 — the pinched Petz divergence rate converges to $\sum_xP(x)\tilde D_\alpha(\rho_x\|\sigma)$
-- statement:
--   **Lemma S.4** (Limit of the pinched divergences). Let $\{P_n\}$ be a sequence of $n$-types converging to a probability distribution $P$, $\sigma$ a full-rank state on $\mathbb C^d$, and $x^n\in T^n_{P_n}$ for every $n$. For $0<\alpha<1$,
--
--   $$\lim_{n\to\infty}\frac1n\bar D_\alpha\big(\mathcal P_{\sigma^{\otimes n}}(\rho_{x^n})\,\big\|\,\sigma^{\otimes n}\big)=\sum_xP(x)\tilde D_\alpha(\rho_x\|\sigma),$$
--
--   with $\bar D$ the Petz and $\tilde D$ the sandwiched Rényi divergence; the limit exists.
--
--   Differences from the source:
--   - encoding: "for any $x^n\in T^n_{P_n}$", $\rho_n$ → a sequence $x^n\in T^n_{P_n}$, one for every $n$, and $\rho_n=\rho_{x^n}$; reason: a limit in $n$ needs one string per $n$; any choice is allowed
--   - encoding: real values → `EReal` values; reason: both sides are finite here
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Lemma S.4, p. 13

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Lemma S.4** (Limit of the pinched divergences; arXiv:2610.01941v1, Lemma S.4, p. 13). Let
`{Pₙ}` be a sequence of `n`-types converging to a probability distribution `P`, and let `σ` be a
full-rank state. Then for any `xⁿ ∈ T^n_{Pₙ}` and `0 < α < 1`,
`lim_{n→∞} (1/n) D̄_α(𝒫_{σ^{⊗n}}(ρ_{xⁿ}) ‖ σ^{⊗n}) = ∑ₓ P(x) D̃_α(ρₓ‖σ)` (B13).

The strings are a sequence `x n ∈ T^n_{Pₙ}`, one for every `n`; `D̄` is the Petz and `D̃` the
sandwiched Rényi divergence; the existence of the limit is part of the claim. -/
theorem lemma_S_4 {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (Pn : ℕ → X → ℝ) (hPn : Filter.Tendsto Pn Filter.atTop (nhds P))
    (x : (n : ℕ) → Fin n → X) (hx : ∀ n, HasType (x n) (Pn n))
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosDef) (hσtr : σ.trace = 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) *
        petzRenyi α (pinch (tensorPow σ n) (chanOut W (x n))) (tensorPow σ n))
      Filter.atTop (nhds (∑ a, ((P a : ℝ) : EReal) * sandwichedRenyi α (W a) σ)) := by sorry

end UnivCQCoding
