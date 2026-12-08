-- Prove2me | Theorems.hex_39.hex_63.Thm_PottsCIZeroFree_Supplement_polydisc_strict_vigoda
-- name    : PottsCIZeroFree.Supplement.polydisc_strict_vigoda
-- status  : Proved
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T14:09:22.639483+00:00
-- url     : https://prove2.me/theorems/39635e96-8464-51e5-abb8-4a0e5aeedd9a
-- title:
--   Theorem 5.2, case (i) above the Vigoda line: Lee–Yang polydisc for $q>11\Delta/6$
-- statement:
--   Let $q,\Delta$ be integers with $\Delta\ge2$ and $q>\tfrac{11}{6}\Delta$, and let $\mathcal G=\mathcal G_\Delta$ be the class of finite simple graphs of maximum degree at most $\Delta$. Then there is $\theta=\theta(q,\Delta)\in(0,1/2]$ such that, for every $G\in\mathcal G$ and every pinning $\tau:\Lambda\to[q]$ (proper or not),
--   $$\widehat Z^\tau_G(\lambda)\neq0\qquad\text{whenever }|\lambda_{u,c}-1|<\theta\quad(u\in V^\tau,\ c\in[q]),$$
--   where $\widehat Z^\tau_G(\lambda)$ is the normalized pinned field polynomial (38). If $\tau$ is proper on $G[\Lambda]$, then also the pinned field polynomial $Z^\tau_G(\lambda)\neq0$ under the same polydisc condition on $V^\tau\times[q]$ provided $\lambda_{v,\tau_v}\neq0$ for every $v\in\Lambda$; in particular $Z^\tau_G(\lambda)\neq0$ whenever $|\lambda_{u,c}-1|<\theta$ for every vertex $u\in V$ and every color $c\in[q]$.
--
--   This is the strict-inequality case of case (i) of Theorem 5.2. In the paper's proof it follows from Proposition 5.1 (field transfer) with the coupling-independence input at $x=0$ supplied by Theorem 4.1 (Vigoda's flip contraction, strict for $q>11\Delta/6$).
--
--   **Formalization Note** The conclusion is the definition `PolydiscZeroFree` used by `PottsCIZeroFree.Supplement.theorem_5_2`, with the same encodings ($q,\Delta$ natural numbers, real thresholds, `lam : V → Fin q → ℂ`, girth as Mathlib's `SimpleGraph.egirth : ℕ∞`); $\theta$ (and $g_{\mathrm{LY}}$) are chosen after $(q,\Delta)$ and before the graph. This statement is one case of the proof of Theorem 5.2, isolated so that Theorem 5.2 follows from its four cases by the integrality argument of that proof.
-- source:
--   Shao, Shi, Coupling Independence Implies Zero-Freeness, arXiv:2610.12456 (PDF sha256 831a1633…), Theorem 5.2, p.27 (PDF p.29), and its proof, pp.27–28 (PDF pp.29–30); case (i) with $q>11\Delta/6$: Theorem 4.1 (p.16) at $x=0$ and Proposition 5.1 (p.26)

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_90.hex_a9.Def_PottsCIZeroFree_Supplement_fieldNormPinned

open Classical

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

theorem polydisc_strict_vigoda (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : (11 / 6 : ℝ) * Δ < q) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ) θ := by sorry

end PottsCIZeroFree.Supplement
