-- Prove2me | Theorems.hex_1e.hex_02.Thm_PottsCIZeroFree_critical_hard_coupling_independence
-- name    : PottsCIZeroFree.critical_hard_coupling_independence
-- status  : Proved
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:52:48.092497+00:00
-- url     : https://prove2.me/theorems/1e029d9b-8906-58a1-a53b-ba76bde16754
-- title:
--   Corollary 4.13, first clause — coupling independence at $x=0$ for $q=11\Delta/6$ (cited from [CFG+25])
-- statement:
--   Let $q,\Delta$ be integers with $\Delta\ge2$ and $q=11\Delta/6$ (so $\Delta$ is a positive multiple of $6$), and let $\mathcal G_\Delta$ be the class of all finite simple graphs of maximum degree at most $\Delta$. Then $\mathcal G_\Delta$ satisfies **coupling independence at the activity $x=0$** with a finite constant: there is $C_0\in[0,\infty)$, depending only on $(q,\Delta)$, such that for every $G=(V,E)\in\mathcal G_\Delta$, every pinning $\tau:\Lambda\to[q]$ with $\Lambda\subseteq V$, every free vertex $r\in V\setminus\Lambda$ and all colors $a,b\in[q]$:
--
--   1. both hard pinned laws $\mu^{\tau^{r=a}}_{G,0}$ and $\mu^{\tau^{r=b}}_{G,0}$ are well defined, i.e. $\widehat Z^{\tau^{r=a}}_G(0)>0$ and $\widehat Z^{\tau^{r=b}}_G(0)>0$;
--   2. their Wasserstein distance for the Hamming metric on colorings of $V\setminus(\Lambda\cup\{r\})$ satisfies
--   $$W_{1,\mathrm{Ham}}\bigl(\mu^{\tau^{r=a}}_{G,0},\,\mu^{\tau^{r=b}}_{G,0}\bigr)\le C_0 .$$
--
--   Here $\tau^{r=a}=\tau\cup\{r\mapsto a\}$, and $\mu^{\tau}_{G,0}$ is the uniform law on the colorings of the free vertices that create no monochromatic edge outside $G[\Lambda]$; the pinning $\tau$ may be improper, and at $x=0$ the child law is defined by the child weights (not by conditioning the parent law).
--
--   This is the first clause of Corollary 4.13 of Shao–Shi, the hard-coloring input on the critical line. The paper does not prove it from its own Section 4 (Vigoda's contraction is not strict at $x=0$ when $q=11\Delta/6$) but takes it from Chen, Feng, Guo, Zhang and Zou [CFG+25, Theorem 20, with the list-contraction input Proposition 22], applied to the two child pinnings and projected onto $V^\tau\setminus\{r\}$. Together with Proposition 4.12 on $[\delta,1]$ it supplies both coupling inputs of Theorem 1.3 when $q=11\Delta/6$.
--
--   **Formalization Note** $q=11\Delta/6$ is `6 * q = 11 * Δ` in ℕ. `CouplingIndependent q (GDelta Δ) C₀ {0}` is the mission's Definition 1.2 with $J=\{0\}$, quantified over graphs on `Fin n`, any $\Lambda$ and any $\tau$. The statement is exactly the first conjunct of `PottsCIZeroFree.corollary_4_13`, isolated as the cited external input.
-- source:
--   Shao, Shi, Coupling Independence Implies Zero-Freeness, arXiv:2610.12456 (PDF sha256 831a1633…), p.25 (PDF p.27), Corollary 4.13, first clause, and its proof, which cites [CFG+25] = X. Chen, W. Feng, H. Guo, X. Zhang, Z. Zou, Deterministic counting from coupling independence, FOCS 2025, https://arxiv.org/abs/2410.23225, Theorem 20 and Proposition 22

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent

open Classical

namespace PottsCIZeroFree

theorem critical_hard_coupling_independence (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : 6 * q = 11 * Δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ CouplingIndependent q (GDelta Δ) C₀ {0} := by sorry

end PottsCIZeroFree
