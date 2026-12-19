-- Prove2me | Theorems.hex_06.hex_25.Thm_AutobidInapprox_gadget_welfare_soundness_approx
-- name    : AutobidInapprox.gadget_welfare_soundness_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:57:06.176913+00:00
-- url     : https://prove2.me/theorems/062521cd-bdd6-5b64-8302-0130520e69cb
-- title:
--   Edge-gadget welfare soundness under $\beta$-approximate equilibria (bound (9), Theorem 3.14)
-- statement:
--   This is the edge-gadget part of the welfare bound (9) underlying Theorem 3.14, in a soundness instance, combining the soundness argument in the proof of Theorem 3.10 with the edge-item term $(1+\epsilon)|E|$. It is stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). In the paper, the incumbent edge autobidder of an edge collects most of its incumbent item exactly when some $m_{e,\sigma}=M$. Otherwise it collects only about $(1+\epsilon)/M$. Soundness of label cover then caps the number of edges of the first kind.
--
--   Let $L$ be a label-cover instance with left vertices $U$, right vertices $V$, alphabet $\Sigma$, edges $E$ (edge $e$ joins $u_e$ and $v_e$) and projections $\Pi_e$. Assume every labeling satisfies at most $\delta_{\mathrm{LC}}|E|$ edges, with $\delta_{\mathrm{LC}}\ge0$.
--
--   Consider an autobidding instance with maximum multiplier $M$ that contains:
--
--   1. for every edge $e$, an edge gadget (Tables 4 and 5) with edge item $e$ (valued $1+\epsilon$ by the edge autobidder), incumbent item $\iota_e$ and label autobidders $c_{e,\sigma}$;
--   2. label autobidders $\ell_1(u,\sigma)$ and $\ell_2(v,\sigma)$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium. Assume $\epsilon>0$, $\beta\ge0$, $\beta(1+\epsilon)<\epsilon$, $1+\beta<M$, $\beta+(1+\epsilon)/M<1$, $\delta\ge0$ and $(1+\beta)(1+\delta)<(1+\epsilon)M$. Suppose:
--
--   1. **(dichotomy)** every label multiplier is $\le1+\epsilon'$ or $\ge(1-\beta)M$, where $1+\epsilon'<(1-\beta)M$;
--   2. **(uniqueness)** if one label of a vertex is high, all its other labels are low;
--   3. **(AND gadgets)** if $m_{\ell_1(u_e,\sigma)}\le1+\epsilon'$ or $m_{\ell_2(v_e,\Pi_e(\sigma))}\le1+\epsilon'$, then $m_{c_{e,\sigma}}\le1+\delta$.
--
--   Then the total value collected on the edge items $e$ and the incumbent edge items $\iota_e$ together satisfies
--
--   $$
--   \sum_{e\in E}\Big(\sum_i x_{i,e}v_{i,e}+\sum_i x_{i,\iota_e}v_{i,\iota_e}\Big)\ \le\ (1+\epsilon)|E|+\delta_{\mathrm{LC}}|E|+|E|\Big(1-\min\Big\{1,\ (1-\beta)^2\Big(\frac{1+\epsilon}{1+\beta}-\frac{1+\delta}{M}\Big)\Big\}+\frac{1+\epsilon}{M}\Big).
--   $$
--
--   This is the gadget part of the upper bound (9) in a soundness instance: roughly $(1+\epsilon)|E|+\delta_{\mathrm{LC}}|E|$. The [completeness bound](p2m:theorem/decc8667-564e-545d-8a7e-9d3c05178b29) together with the [edge-item welfare](p2m:theorem/1861dc78-e0d5-5590-bb67-4f0b65a0a1a8) gives roughly $(2+\epsilon)|E|$ for a satisfiable instance. The ratio of the two approaches $2$, the threshold of Theorem 3.14.
--
--   **Formalization Note** The hypotheses are the conclusions of the [label-gadget dichotomy](p2m:theorem/4e5f8737-9bc5-5f35-9150-526d48d24185) and the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb), taken as inputs.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, welfare bound (9) (p. 16), Lemma 3.13, Theorem 3.14; soundness argument in the proof of Theorem 3.10 (pp. 28-29); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Gadget welfare soundness under approximate equilibria** (arXiv:2602.09110v1, welfare bound
(9), p. 16, both edge terms, with Theorem 3.14 and the soundness argument in the proof of
Theorem 3.10, pp. 28-29; Definition 2.5 and Remark 2.7). In the setting of
`welfare_soundness_approx` (label-cover soundness `δ_LC`, label dichotomy and uniqueness, AND
gadgets), the total value collected on the edge items and the incumbent edge items together is at
most `(1 + ε)|E| + δ_LC |E| + |E| (1 − min(1, (1 − β)² ((1 + ε)/(1 + β) − (1 + δ)/M)) + (1 + ε)/M)`. -/
theorem gadget_welfare_soundness_approx {N S : Type} [Fintype N] [Fintype S] (L : LabelCover)
    (δLC : ℝ) (hδLC : 0 ≤ δLC) (hL : L.AtMostSat δLC) (I : Instance N S) (ε ε' β δ : ℝ)
    (edgeB incB : Fin L.m → N) (c : Fin L.m → Fin L.s → N) (edgeItem incItem : Fin L.m → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (ℓ₁ : Fin L.a → Fin L.s → N) (ℓ₂ : Fin L.b → Fin L.s → N)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (hgap : 1 + ε' < (1 - β) * I.M)
    (hd₁ : ∀ u σ, m (ℓ₁ u σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₁ u σ))
    (hd₂ : ∀ v σ, m (ℓ₂ v σ) ≤ 1 + ε' ∨ (1 - β) * I.M ≤ m (ℓ₂ v σ))
    (hu₁ : ∀ u σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₁ u σ) → m (ℓ₁ u σ') ≤ 1 + ε')
    (hu₂ : ∀ v σ σ', σ ≠ σ' → (1 - β) * I.M ≤ m (ℓ₂ v σ) → m (ℓ₂ v σ') ≤ 1 + ε')
    (hAND : ∀ e σ, (m (ℓ₁ (L.edge e).1 σ) ≤ 1 + ε' ∨ m (ℓ₂ (L.edge e).2 (L.proj e σ)) ≤ 1 + ε') →
      m (c e σ) ≤ 1 + δ) :
    ∑ e, (∑ i, x i (edgeItem e) * I.val i (edgeItem e) +
        ∑ i, x i (incItem e) * I.val i (incItem e)) ≤
      (1 + ε) * L.m + δLC * L.m +
        L.m * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
          (1 + ε) / I.M) := by
  sorry

end AutobidInapprox
