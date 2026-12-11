-- Prove2me | Theorems.hex_05.hex_ee.Thm_MFInterchange_lemma_D8_rounding_exists
-- name    : MFInterchange.lemma_D8_rounding_exists
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:13:05.972803+00:00
-- url     : https://prove2.me/theorems/05ee5e0e-33fa-5942-9e35-cbe6696d1c61
-- title:
--   Existence of the rounding of a point of the ordered simplex to a Young diagram
-- statement:
--   For $x$ in the ordered simplex $\Delta^\downarrow_d$ and $n\in\mathbb N$, the rounding $R_n(x)$ (floors of $nx_i$ for the first $d-1$ coordinates, the remainder in the last, then sorted decreasingly) is a Young diagram with $n$ boxes and at most $d$ rows, i.e. some $\lambda\in\Omega_{n,d}$ satisfies $\mathrm{IsRounding}_n(x,\lambda)$. Proof idea: all entries are nonnegative integers summing to $n$; sorting them decreasingly gives a partition whose multiset of rows equals that of $\hat R_n(x)$.

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- The rounding map is well defined: for `x ∈ Δ↓_d` and every `n`, the composition `R̂_n(x)`
has nonnegative entries summing to `n`, so its decreasing rearrangement is a diagram
`λ = R_n(x) ∈ Ω_{n,d}`. -/
theorem lemma_D8_rounding_exists (d n : ℕ) (x : Fin d → ℝ) (hx : x ∈ orderedSimplex d) :
    ∃ lam : Omega d n, IsRounding n x lam := by sorry

end MFInterchange
