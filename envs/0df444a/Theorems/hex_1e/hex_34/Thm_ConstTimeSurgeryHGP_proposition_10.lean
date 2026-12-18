-- Prove2me | Theorems.hex_1e.hex_34.Thm_ConstTimeSurgeryHGP_proposition_10
-- name    : ConstTimeSurgeryHGP.proposition_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:27.637486+00:00
-- url     : https://prove2.me/theorems/1e344029-2972-5c5c-870f-df6a78e108b9
-- title:
--   Proposition 10: the toric compacted code has $d_1(\operatorname{cone}(\bar f))\ge d$
-- statement:
--   In the toric setting of Appendix B, let $b_1,\dots,b_t\in\mathbb F_2^M$ be linearly independent and, for each $i$, let $g[i]:G[i]_\bullet\to C'_\bullet$ be a three-term gadget measuring $((b_i\otimes\mathbf 1_d)\otimes e_l,0)$ with gadget conditions 2, 3 (for $L=b_i\otimes\mathbf 1_d$) and 4, and with condition (B15) for $B^\perp=\operatorname{span}\{b_1,\dots,b_t\}^\perp$. Let $f[i]=g[i]\otimes\mathrm{id}_D$ and $\bar f=\bar f[t]=\sum_{i\le t}f'[i]$. Then the compacted code satisfies
--
--   $$
--   d_1(\operatorname{cone}(\bar f))\ge d .
--   $$
--
--   This is the $Z$-distance part of fast surgery condition 1 for toric-code surgeries, whose gadgets do not satisfy the Cheeger condition used in the main text.
--
--   **Formalization Note** $\operatorname{cone}(\bar f)$ is `compactedCode fun i => (g i).tensorId (cycComplex d)`.
--
--   Differences from the source:
--   - reading: $g[i]^{-1}_1$ in (B15) → the transpose $g[i]_1^{\top}$, with $B^\perp$ the orthogonal complement of $\operatorname{span}\{b_i\}$; reason: its use in (B19), (B25) and the proof of Proposition 10 (p. 28).
--   - generalization: gadget conditions 2-5 → conditions 2-4; reason: the size bound plays no role in the distance.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 10, p. 28 (proof eqs. (B26)-(B31), pp. 28-29)

import Mathlib
import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

namespace ConstTimeSurgeryHGP

/-- Proposition 10 (arXiv:2603.02157v1, p. 28): in the toric setting of Appendix B with `t`
surgeries measuring `((b_i ⊗ 1_d) ⊗ e_l, 0)`, `b_1, …, b_t ∈ 𝔽₂^M` linearly independent, each
gadget satisfying gadget conditions 2-4 and (B15) for `B^⊥ = span{b_1, …, b_t}^⊥`, the
compacted code `cone(f̄)`, `f̄ = Σ_i f′[i]`, `f[i] = g[i] ⊗ id_D`, has `d_1(cone(f̄)) ≥ d`. -/
theorem proposition_10 {M d t : ℕ} (b : Fin t → Fin M → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) (toricCopies M d)) (w : ℕ)
    (hg : ∀ i, IsToricGadget (g i) (b i) w) (hB15 : ∀ i, CondB15 (g i) (orthSubspace b)) :
    (d : ℕ∞) ≤ (compactedCode fun i => (g i).tensorId (cycComplex d)).sysDist 1 := by sorry

end ConstTimeSurgeryHGP
