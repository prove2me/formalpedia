-- Prove2me | Theorems.hex_30.hex_fc.Thm_AutobidInapprox_lemma_4_3_display_threshold
-- name    : AutobidInapprox.lemma_4_3_display_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:51:01.072969+00:00
-- url     : https://prove2.me/theorems/30fc08dd-643f-5df0-87d9-84303cb5716c
-- title:
--   Lemma 4.3 with the proof's threshold $\lambda M(|\Sigma|-1)/K+1$
-- statement:
--   This is Lemma 4.3 for the threshold that appears in the display of its proof (p. 32), $\lambda M(|\Sigma|-1)/K+1$. The statement of the lemma uses $\lambda M|\Sigma|/K+1$ instead.
--
--   Consider the label assignment gadget with $|\Sigma|\ge2$ labels, scale $\eta>0$, $M\ge1$ and $K>0$, and a second-price sequence over $T$ rounds satisfying the $\beta$-approximate time-average RoS constraints with $\beta\le\eta M$ (Definition 4.1). Let $\bar m^{(t)}$ be the second highest label multiplier in round $t$. If $\lambda(|\Sigma|-1)>|\Sigma|$, then
--
--   $$
--   \Bigl|\Bigl\{t\in[T]:\ \bar m^{(t)}\le\frac{\lambda M(|\Sigma|-1)}{K}+1\Bigr\}\Bigr|\ \ge\ T\Bigl(1-\frac{2|\Sigma|}{\lambda(|\Sigma|-1)}\Bigr).
--   $$
--
--   With the display's threshold, the guaranteed fraction of sound rounds is therefore $1-\frac{2|\Sigma|}{\lambda(|\Sigma|-1)}$ rather than $\frac{\lambda-2}{\lambda}$. The two coincide in the limit $|\Sigma|\to\infty$. This complements [lemma43_counting_arith](p2m:theorem/db9059bb-e7b2-548f-8714-9956e9f2ce7c).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 4.3 (pp. 19-20) and the display in its proof (p. 32, PDF p. 34) using the threshold lambda*M*(|Sigma|-1)/K + 1.

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
theorem lemma_4_3_display_threshold {L : Type} [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K)
    (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsSecondPriceSeq T β m x) (lam : ℝ)
    (hlam : (Fintype.card L : ℝ) < lam * (Fintype.card L - 1)) (hβ : β ≤ η * M) :
    (T : ℝ) * (1 - 2 * Fintype.card L / (lam * (Fintype.card L - 1))) ≤
      (((Finset.Icc 1 T).filter
        (fun t => secondHighest (m t) ≤ lam * M * (Fintype.card L - 1) / K + 1)).card : ℝ) := by
  sorry
end AutobidInapprox
