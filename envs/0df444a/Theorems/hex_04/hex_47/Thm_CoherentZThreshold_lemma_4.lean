-- Prove2me | Theorems.hex_04.hex_47.Thm_CoherentZThreshold_lemma_4
-- name    : CoherentZThreshold.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:58.040704+00:00
-- url     : https://prove2.me/theorems/044787cf-3231-58fc-9aa8-1e051457cfa9
-- title:
--   Lemma 4: Fourier identity for $A_{s,u}A_{s,v}\mathbf 1[u\ne v]$ and $B_{u,v}\le\max\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For all $\mathbf u,\mathbf v\in\mathbb F_2^k$ and $\mathbf s\in\mathbb F_2^{m_X}$,
--   $$A_{\mathbf s,\mathbf u}A_{\mathbf s,\mathbf v}\mathbf 1[\mathbf u\ne\mathbf v]=2^{-2k-m_X}\sum_{\alpha,\mu\in\mathbb F_2^k,\ \mathbf x\in\mathbb F_2^{m_X}}(-1)^{\alpha\cdot(\mathbf u+\mathbf v)+\mu\cdot\mathbf v+\mathbf s\cdot\mathbf x}\big[g_{\alpha,\alpha+\mu}(\mathbf x)-g_{\mathrm{ave}|\mu}(\mathbf x)\big]\quad(95),$$
--   and consequently, for $\mathbf u\ne\mathbf v$, $B_{\mathbf u,\mathbf v}\le\max_{\alpha,\mu}\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A$ (96). No complex conjugation appears in the products.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: $\max_{\mathbf u}$ / $\max_{\alpha,\mu}$ over a finite set → `⨆` over the finite nonempty type; reason: the real supremum of a finite nonempty family is its maximum
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Lemma 4, p. 10

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Lemma 4** (Eqs. (95)–(96), p. 10). For all `u, v ∈ 𝔽₂^k` and `s ∈ 𝔽₂^{m_X}`,
`A_{s,u} A_{s,v} 1[u ≠ v] = 2^{−2k−m_X} Σ_{α,µ,x} (−1)^{α·(u+v)+µ·v+s·x} [g_{α,α+µ}(x) − g_ave|µ(x)]`
(no complex conjugation), and consequently `B_{u,v} ≤ max_{α,µ} ‖g_{α,α+µ} − g_ave|µ‖_A` for `u ≠ v`. -/
theorem lemma_4 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (u v : F2Vec k) (s : F2Vec mX),
      amp C θ s u * amp C θ s v * (if u ≠ v then 1 else 0) =
        ((2 : ℂ) ^ (2 * k + mX))⁻¹ *
          ∑ α : F2Vec k, ∑ μ : F2Vec k, ∑ x : F2Vec mX,
            sgn (α ⬝ᵥ (u + v) + μ ⬝ᵥ v + s ⬝ᵥ x) * (gConv C θ α (α + μ) x - gAve C θ μ x)) ∧
    (∀ u v : F2Vec k, u ≠ v →
      pairOverlap C θ u v ≤ ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2)) := by sorry

end CoherentZThreshold
