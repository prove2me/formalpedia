-- Prove2me | Theorems.hex_0f.hex_c7.Thm_SteinerNav_Supplement_lemma_5_8
-- name    : SteinerNav.Supplement.lemma_5_8
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:28:45.184782+00:00
-- url     : https://prove2.me/theorems/0fc7c722-faa7-538a-a92e-83acaeeceb58
-- title:
--   Lemma 5.8 — simultaneous spherical-cap occupancy on the two-shell instance
-- statement:
--   Let $n\ge4$, $m=\lfloor n/2\rfloor$, and $0<\gamma\le1$. Assume $(d-1)\gamma\ge128\ln n$. Draw $m$ target directions and $m$ source directions independently and uniformly on the unit sphere in $\mathbb R^d$. There is a measurable event of probability at least $1-1/n$ on which every direction has unit norm, the source directions are distinct, and every cap with unit axis $w$ contains at most $K$ target samples, where
--   $$
--   \operatorname{Cap}(w,\sqrt\gamma/2)=\{x\in S^{d-1}:\langle x,w\rangle>\sqrt\gamma/2\},
--   \qquad K=\left\lceil\frac{512}{\gamma}\ln\frac{2}{\gamma}\right\rceil.
--   $$
--   This simultaneous cap bound applies even when the cap axis is chosen after the samples are drawn, as in the graph lower bound of Theorem 4.
--
--   **Formalization Note** The cap count is over sample indices, as in the union bound in the source. The statement also records two probability-one properties of the joint sample law, unit norms and distinct source directions. The dimension hypothesis gives $d\ge2$, so the uniform spherical law has no atoms.
-- source:
--   Conway, Dhulipala, Farach-Colton, Shechter, Suel, Wen, Sparse α-Navigable Graphs in Euclidean Space via Steiner Points, STOC 2027 submission #1396, §5.2, Lemma 5.8, pp. 14–15 (PDF pp. 14–15), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1396.pdf

import Definitions.hex_de.hex_37.Def_SteinerNav_Supplement_twoShell

open MeasureTheory
open scoped RealInnerProductSpace

namespace SteinerNav.Supplement

theorem lemma_5_8 (d n : ℕ) (hn : 4 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hd : 128 * Real.log n ≤ ((d : ℝ) - 1) * γ) :
    ∃ G : Set (TwoShellSpace (n / 2) d), MeasurableSet G ∧
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ twoShellLaw (n / 2) d G ∧
      ∀ ω ∈ G, (∀ i, ‖ω.1 i‖ = 1) ∧ (∀ i, ‖ω.2 i‖ = 1) ∧ Function.Injective ω.2 ∧
        ∀ w : Pt d, ‖w‖ = 1 →
          ((Finset.univ.filter fun i : Fin (n / 2) =>
            Real.sqrt γ / 2 < ⟪ω.1 i, w⟫).card : ℕ) ≤
              ⌈512 / γ * Real.log (2 / γ)⌉₊ := by sorry

end SteinerNav.Supplement
