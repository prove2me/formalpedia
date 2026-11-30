-- Prove2me | Theorems.hex_33.hex_08.Thm_PriceCapacities_UpperBound_Support_lemma_7_2
-- name    : PriceCapacities.UpperBound.Support.lemma_7_2
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:32:29.403709+00:00
-- url     : https://prove2.me/theorems/33081c70-527f-44bf-980e-e4c476335517
-- title:
--   Lemma 7.2 — covering sampled error vectors in bounded dimension
-- statement:
--   In a pseudometric space of doubling dimension or distance pseudodimension $q$, fix $k\geq1$ centers, a reference clustering of a weighted input, and two balanced-pair samples of budget $T\geq1$. For $0<\alpha\leq1$ the normalized $k$-median error vectors admit a Euclidean $\alpha$-net $N$ with $$\log |N|\leq C k(q+1)\log(2(T+k)k/\alpha).$$ The universal constant is common to both dimension hypotheses.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Nets.lean#L2706

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem lemma_7_2 : ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [PseudoMetricSpace X] (q k : ℕ) [NeZero k],
    (HasDoublingDim X q ∨ HasDistPseudoDim X q) →
    ∀ (P : WSet X) (αref : ℝ) (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ),
      1 ≤ T → 0 < α → α ≤ 1 →
      ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ C * k * (q + 1) * Real.log (2 * (T + k) * k / α) := by sorry

end PriceCapacities.UpperBound.Support
