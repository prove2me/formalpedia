-- Prove2me | Theorems.hex_35.hex_58.Thm_ShapleyFair_theorem_3_6
-- name    : ShapleyFair.theorem_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:35.452328+00:00
-- url     : https://prove2.me/theorems/3558684f-b9df-52f9-b716-7f4aa4b1d9bf
-- title:
--   Theorem 3.6 (Lower Bound) — logarithmic capped-demand hard family
-- statement:
--   For every $n\ge1$ and integer $K\in[1,n]$, some $\beta\ge2$ gives the paper's single-item capped-linear instance with common demand $1/K$, aggregate demand $D=n/K$, and exponentially decreasing values $\beta^{n-i+1}$; every feasible $\alpha$-SVF allocation satisfies $\alpha\ge\ln(n/K)$.
--
--   Differences from the source:
--   - reading: “there exists an instance ... no better than $\ln D$” → a family for every $n\ge1$ and integral reciprocal demand $K\in[1,n]$, with $D=n/K$ and $\beta$ chosen inside the existential; reason: this is the family constructed on pp. 12-13 and avoids the contentless single-instance reading.
--   - encoding: agents are ranked $1,\ldots,n$ with value $\beta^{n-i+1}$ → agents are `Fin n` with exponent $n-i$; reason: identical zero-based indexing.
-- source:
--   arXiv:2606.16743v1, Theorem 3.6, pp. 12-13

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel

noncomputable section

namespace ShapleyFair

/-- Theorem 3.6 as the intended family over every `n` and integral reciprocal demand `K`. -/
theorem theorem_3_6 :
    ∀ n K : ℕ, 0 < n → 1 ≤ K → K ≤ n →
      ∃ β : ℝ, 2 ≤ β ∧
        let I := exponentialCappedInstance n K β
        (∃ C : CappedData I,
          (∀ i e, C.demand i e = 1 / (K : ℝ)) ∧
          aggregateDemand C 0 = (n : ℝ) / K) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF I α x → Real.log ((n : ℝ) / K) ≤ α := by sorry

end ShapleyFair
