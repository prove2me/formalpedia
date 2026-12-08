-- Prove2me | Theorems.hex_2c.hex_e0.Thm_StabPolytopeMagic_eq_A12
-- name    : StabPolytopeMagic.eq_A12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:14.888705+00:00
-- url     : https://prove2.me/theorems/2ce0259f-f5ef-52fc-a690-8b31ebf7f402
-- title:
--   Eq. (A12) (proof of Theorem 1) — $Q_d<a_*^{-1}=2.181847$ for every qubit dimension
-- statement:
--   For every $n\ge1$ and $d=2^n$, the set $\{\mathrm{Tr}(A^2): A\in\Lambda_n\}$ is bounded above and
--   $$Q_d<a_*^{-1}=2.181847\qquad(A12).$$
--
--   Differences from the source:
--   - encoding: Q_d = max_{A∈Λ_n} Tr(A²) → Q n as a real sSup together with the conclusion that the set is bounded above; reason: the boundedness conjunct rules out the junk value of sSup on an unbounded set; for a bounded set the sSup is the maximum since Λ_n is compact
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (A12) (proof of Theorem 1), p. 8

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (A12) (proof of Theorem 1), arXiv:2609.03944v3, p. 8. `Q_d < a∗⁻¹ = 2.181847` for every qubit
dimension `d = 2^n`, `n ≥ 1`; the set `{Tr(A²) : A ∈ Λ_n}` is bounded above, so `Q_d` is its
genuine supremum (the maximum of Eq. (A1)). -/
theorem eq_A12 (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {q : ℝ | ∃ A ∈ Lambda n, q = (trace (A * A)).re} ∧ Q n < aStar⁻¹ := by sorry

end StabPolytopeMagic
