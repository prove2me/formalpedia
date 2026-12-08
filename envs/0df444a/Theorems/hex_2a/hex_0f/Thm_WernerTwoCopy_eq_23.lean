-- Prove2me | Theorems.hex_2a.hex_0f.Thm_WernerTwoCopy_eq_23
-- name    : WernerTwoCopy.eq_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:42.514484+00:00
-- url     : https://prove2.me/theorems/2a0f6eca-8021-5bcd-90f4-48ce4a6baaf8
-- title:
--   Eq. (23) — $|\mathrm{tr}\,C|^2\le\mathrm{rank}(C)\,\|C\|_F^2$
-- statement:
--   For every $C\in M_N(\mathbb C)$,
--
--   $$
--   |\mathrm{tr}(C)|^2\le\mathrm{rank}(C)\,\|C\|_F^2 .
--   $$
--
--   No hermiticity of $C$ is assumed. With $\mathrm{rank}\,C\le2$ it gives $|\mathrm{tr}\,C|^2\le2\|C\|_F^2$, the bound used in the proof of Corollary C.
--
--   Differences from the source:
--   - encoding: $N$ a positive integer (Section 5.1) → $N\in\mathbb N$, $N=0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 5.8, Eq. (23), p. 6

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Eq. (23)** (rank and trace), arXiv:2607.24309v1, p. 6. For every `C ∈ M_N(ℂ)`,
`|tr C|² ≤ rank(C) ‖C‖_F²`. -/
theorem eq_23 (N : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ‖C.trace‖ ^ 2 ≤ (C.rank : ℝ) * frobSq C := by sorry

end WernerTwoCopy
