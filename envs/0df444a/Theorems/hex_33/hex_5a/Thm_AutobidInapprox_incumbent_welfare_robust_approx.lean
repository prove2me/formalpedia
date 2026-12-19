-- Prove2me | Theorems.hex_33.hex_5a.Thm_AutobidInapprox_incumbent_welfare_robust_approx
-- name    : AutobidInapprox.incumbent_welfare_robust_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:10:51.563013+00:00
-- url     : https://prove2.me/theorems/335a9c3a-751e-524d-9db0-0fb48e329c41
-- title:
--   Incumbent edge item welfare under $\beta$-approximate equilibria, robust inputs (bound (9))
-- statement:
--   This is a **robust** form of the [welfare bound for the incumbent edge item under approximate equilibria](p2m:theorem/538dd590-c42e-51aa-91fe-582f744c6446), i.e. of bound (9) and the completeness bound before Theorem 3.14. A satisfied edge constraint is now only required to have $m_{e,\sigma}\ge(1-\beta)M$ for some $\sigma$, and a violated one $m_{e,\sigma}\le1+\delta$ for all $\sigma$. These are the outputs of the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb) under Definition 2.5 (Remark 2.7).
--
--   In the edge gadget of Tables 4 and 5:
--
--   1. the edge autobidder values the edge item at $1+\varepsilon$ and the incumbent edge item at $(1+\varepsilon)/M$;
--   2. the incumbent edge autobidder values the incumbent edge item at $1$;
--   3. the autobidders with multipliers $m_{e,\sigma}$ value the edge item at $1/M$.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium with
--
--   $$
--   0\le\beta,\quad \beta(1+\varepsilon)<\varepsilon,\quad 1+\beta<M,\quad \beta+\frac{1+\varepsilon}M<1,\quad \delta\ge0,\quad (1+\beta)(1+\delta)<(1+\varepsilon)M,
--   $$
--
--   and let $W=\sum_ix_{i,\mathrm{inc}}v_{i,\mathrm{inc}}$ be the welfare of the incumbent edge item. Then:
--
--   1. if $m_{e,\sigma}\ge(1-\beta)M$ for some $\sigma$, then
--   $$W\ \ge\ 1-\frac{\varepsilon+2\beta}{1-\beta-\frac{1+\varepsilon}M};$$
--   2. if $m_{e,\sigma}\le1+\delta$ for all $\sigma$, then
--   $$W\ \le\ 1-\min\Big\{1,(1-\beta)^2\Big(\frac{1+\varepsilon}{1+\beta}-\frac{1+\delta}M\Big)\Big\}+\frac{1+\varepsilon}M .$$
--
--   So a satisfied edge yields welfare close to $1$ on the incumbent item, and a violated edge yields welfare close to $0$. This is the per-edge gap that drives the welfare hardness of Theorem 3.14.
--
--   **Formalization Note** The gadget is the structure `EdgeGadget`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, bound (9) and the completeness bound before Theorem 3.14 (p. 16), Lemma 3.13, Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Welfare of the incumbent edge item under approximate equilibria, robust form**
(arXiv:2602.09110v1, bound (9) and the completeness bound before Theorem 3.14, p. 16, with
Lemma 3.13 and Remark 2.7). In an instance containing the edge gadget of Tables 4 and 5, let
`(m, x)` be a `β`-approximate autobidding equilibrium (Definition 2.5) with `0 ≤ β`,
`β(1+ε) < ε`, `1 + β < M`, `β + (1+ε)/M < 1`, `δ ≥ 0` and `(1+β)(1+δ) < (1+ε)M`, and let
`W = Σ_i x_{i,inc} v_{i,inc}` be the welfare of the incumbent edge item.
1. If `m_{e,σ} ≥ (1 − β) M` for some `σ`, then `W ≥ 1 − (ε+2β)/(1 − β − (1+ε)/M)`.
2. If `m_{e,σ} ≤ 1 + δ` for all `σ`, then
   `W ≤ 1 − min{1, (1−β)²((1+ε)/(1+β) − (1+δ)/M)} + (1+ε)/M`. -/
theorem incumbent_welfare_robust_approx {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β δ : ℝ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M) (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ)
    (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    ((∃ σ, (1 - β) * I.M ≤ m (c σ)) →
      1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M) ≤ ∑ i, x i incItem * I.val i incItem) ∧
    ((∀ σ, m (c σ) ≤ 1 + δ) →
      ∑ i, x i incItem * I.val i incItem ≤
        1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) + (1 + ε) / I.M) := by
  sorry

end AutobidInapprox
