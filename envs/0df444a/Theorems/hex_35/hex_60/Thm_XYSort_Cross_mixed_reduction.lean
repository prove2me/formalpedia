-- Prove2me | Theorems.hex_35.hex_60.Thm_XYSort_Cross_mixed_reduction
-- name    : XYSort.Cross.mixed_reduction
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:49:36.442862+00:00
-- url     : https://prove2.me/theorems/356057a8-0f59-57bb-a1a3-ee87bc740329
-- title:
--   A simultaneous block reduction for ordered matchings
-- statement:
--   Let $M\le n^2$ comparisons of indexed sums be labeled by matchings. Within each label, neither list of endpoints contains a repetition. For all sufficiently large $n$, one can fix the heavy-row data and an exceptional set of reduction tapes, of probability at most $3n^{-9}$, independently of the real input.
--
--   Outside this set, for every assignment of input values giving positive nondecreasing comparison gaps, there is an encoded family of feasible systems with a second exception estimate
--
--   $$
--   \Pr[\text{a sampled system admits a solution violating the reconstruction guarantee}]\le n^{-8}.
--   $$
--
--   Each block sample has an integer assignment meeting its sample error bound. The reconstruction guarantee holds for every such assignment on the good tapes. The two stages let the block samples be drawn after the reduction has fixed the systems.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 6–14, Sections 4 and 5, in particular Claims 4.1 and 4.2. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {X : RoundTape n}
/-- Sections 4 and 5 for an arbitrary list of matching comparisons in
positive, nondecreasing gap order. Sampling the rows is conditional on
the first random tape, and the guarantee is uniform in the solver output. -/
theorem mixed_reduction :
    ∀ᶠ n : ℕ in atTop, ∀ M ≤ n^2,
      ∀ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i = tag j → P i = P j → i = j) →
      (∀ i j, tag i = tag j → Q i = Q j → i = j) →
      ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
      ∃ B : Finset (RoundTape n),
        (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
        ∀ X ∉ B, ∀ a : Input n → ℝ, (∀ i, 0 < gap P Q a i) → Monotone (gap P Q a) →
          ∃ F : Family M, Encoded P Q X D F ∧ F.Solves P Q := by sorry
end XYSort.Cross
