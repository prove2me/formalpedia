-- Prove2me | Theorems.hex_1e.hex_22.Thm_GeneralQPA_lemma_S4_22
-- name    : GeneralQPA.lemma_S4_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:39.94573+00:00
-- url     : https://prove2.me/theorems/1e227293-c396-50a2-8106-534d92eefb34
-- title:
--   Lemma S4.22 — exponential rate $\Phi$ of the intensive numerator
-- statement:
--   Fix removal rates $R^\infty_\ell\ge0$ with $R^\infty_\ell=0$ for $\ell<k$, and $\delta^\infty_{k,\ell}>0$ for $\ell>k$. Let $[\varsigma_n]\vdash_d n$ and valid removal vectors $\mathbf m(n)$ with $m_\ell=nR^\infty_\ell+o(n)$, and $\Delta_{k,\ell}=n\delta^\infty_{k,\ell}+o(n)$ for $\ell>k$. For fixed edge variables $t$, the intensive numerator
--
--   $$I_n(t)=\binom{m}{\mathbf m}\prod_{\ell=1}^{k-1}\frac{(-t_{\ell,d})^{\overline{m_\ell}}}{(\tilde\Delta_{k,\ell}+1)^{\overline{m_\ell}}}\prod_{\ell=k+1}^{d}\frac{(t_{\ell-1,d}+1)^{\overline{m_\ell}}}{(\tilde\Delta_{k,\ell}+1)^{\overline{m_\ell}}}$$
--
--   satisfies $I_n(t)\le e^{n\Phi+o(n)}$ with
--
--   $$\Phi=g(R^\infty)-g(R^\infty_k)+\sum_{\ell=k+1}^{d}\big(g(\delta^\infty_{k,\ell})-g(\delta^\infty_{k,\ell}+R^\infty_\ell)\big),\qquad R^\infty=\sum_\ell R^\infty_\ell,\ g(x)=x\ln x.$$
--
--   Differences from the source:
--   - reading: nonnegative integers m_ℓ and gaps ∆_{k,ℓ} (ℓ > k) → a sequence of sectors [ς_n] ⊢_d n with valid removal vectors m(n) (m_ℓ ≤ ∆_{ℓ,ℓ+1}); reason: the setting of Eq. (S118) the lemma estimates; the factors with ℓ < k involve ∆_{k,ℓ} and are undefined otherwise
--   - encoding: m_ℓ = nR^∞_ℓ + o(n), ∆_{k,ℓ} = nδ^∞_{k,ℓ} + o(n), I_n(t) ≤ e^{nΦ+o(n)} → m_ℓ/n → R^∞_ℓ, ∆_{k,ℓ}/n → δ^∞_{k,ℓ}; ∃ η_n → 0 with I_n(t) ≤ e^{nΦ + nη_n} eventually; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.22, p. 32 (PDF 48)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.22 (Exponential rate of the intensive numerator), PDF 48. Fix rates `R^∞_ℓ ≥ 0` with
`R^∞_ℓ = 0` for `ℓ < k`, and `δ^∞_{k,ℓ} > 0` for `ℓ > k`. Let `[ς_n] ⊢_d n` and removal vectors
`m(n)` (valid for `[ς_n]`) with `m_ℓ = nR^∞_ℓ + o(n)` and `∆_{k,ℓ} = nδ^∞_{k,ℓ} + o(n)` (`ℓ > k`).
Then, for fixed edge variables `t`, `I_n(t) ≤ e^{nΦ + o^{(n)}(n)}` (Eq. (S194)) with `Φ` of Eq. (S195). -/
theorem lemma_S4_22 {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ Rinf ℓ)
    (hRk : ∀ ℓ, ℓ < k → Rinf ℓ = 0) (hδ : ∀ ℓ, k < ℓ → 0 < δ ℓ)
    (ς : ℕ → YD d) (hς : ∀ n, ς n ∈ partitionsOf d n) (mv : ℕ → Fin d → ℕ)
    (hmv : ∀ n (i : Fin d) (h : i.val + 1 < d), (mv n i : ℤ) ≤ ς n i - ς n (nextRow i h))
    (hmlim : ∀ ℓ, Tendsto (fun n : ℕ => (mv n ℓ : ℝ) / n) atTop (𝓝 (Rinf ℓ)))
    (hΔlim : ∀ ℓ, k < ℓ → Tendsto (fun n : ℕ => ((ς n k - ς n ℓ : ℤ) : ℝ) / n) atTop (𝓝 (δ ℓ)))
    (tt : ℕ → ℕ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      intensiveNumerator (ς n) k (mv n) tt ≤
        Real.exp ((n : ℝ) * phiRate k Rinf δ + (n : ℝ) * η n) := by sorry

end GeneralQPA
