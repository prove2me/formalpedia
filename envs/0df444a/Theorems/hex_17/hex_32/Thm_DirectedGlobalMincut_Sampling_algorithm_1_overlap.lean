-- Prove2me | Theorems.hex_17.hex_32.Thm_DirectedGlobalMincut_Sampling_algorithm_1_overlap
-- name    : DirectedGlobalMincut.Sampling.algorithm_1_overlap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:36:06.201553+00:00
-- url     : https://prove2.me/theorems/173287f3-4d22-517a-b692-b5afac39705a
-- title:
--   Algorithm 1 keeps $\mathbb E|T'\cap T|=(n-1+h(T))/2$ arcs of $T$
-- statement:
--   How much of the current arborescence one step of Algorithm 1 keeps.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R^E_{\ge0}$ satisfy Lemma 3.1 (b)–(c):
--   $$h(E)=n-1,\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S .$$
--   Then the output $T'$ of Algorithm 1 driven by $h$ is a random spanning $r$-arborescence with
--   $$\mathbb E\,|T'\cap T|=\frac{n-1+h(T)}{2},\qquad \mathbb E\,|T'\setminus T|=\frac{n-1-h(T)}{2}.$$
--
--   In particular, one step keeps at least half of the arcs of $T$ in expectation and replaces at most $(n-1)/2$ of them. Both identities follow by summing $\mathbb E[\mathbf 1_{T'}]=(\mathbf 1_T+h)/2$, first over the arcs of $T$ and then over the other arcs.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Algorithm 1 and the identity E[1_{T'}] = (1_T + E[f])/2 (p. 4), summed over the arcs of T and over the remaining arcs; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem algorithm_1_overlap {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (T' : ι → Finset (Fin m)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 < p i → IsTree G r (T' i)) ∧
      ∑ i, p i * ((T' i ∩ T).card : ℝ) = ((n : ℝ) - 1 + ∑ e ∈ T, h e) / 2 ∧
      ∑ i, p i * ((T' i \ T).card : ℝ) = ((n : ℝ) - 1 - ∑ e ∈ T, h e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
