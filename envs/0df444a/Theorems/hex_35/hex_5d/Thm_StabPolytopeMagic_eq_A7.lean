-- Prove2me | Theorems.hex_35.hex_5d.Thm_StabPolytopeMagic_eq_A7
-- name    : StabPolytopeMagic.eq_A7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:44.629348+00:00
-- url     : https://prove2.me/theorems/355de861-5e07-57c2-b150-9e835e9d16e3
-- title:
--   Eq. (A7) (proof of Theorem 1) — sharp third-moment bound $\mathrm{Tr}(A^3)\le T_d(q)$ for trace-one Hermitian $A$
-- statement:
--   For every Hermitian $d\times d$ matrix $A$ with $\mathrm{Tr}A=1$ and $\mathrm{Tr}(A^2)=q$,
--   $$\mathrm{Tr}(A^3)\le T_d(q):=\frac{3q}{d}-\frac{2}{d^2}+\frac{d-2}{\sqrt{d(d-1)}}\Big(q-\frac1d\Big)^{3/2}\qquad(A7).$$
--   Stated for every $d\ge2$.
--
--   Differences from the source:
--   - generalization: d = 2^n, n ≥ 1 (the qubit dimension of the appendices) → every integer d ≥ 2; reason: the bound is a spectral statement about d eigenvalues and the proof never uses d = 2^n; every d = 2^n with n ≥ 1 is an instance
--   - encoding: Tr(A²), Tr(A³) → real parts Re Tr(A²), Re Tr(A³); (q − 1/d)^{3/2} as a real power; reason: traces of powers of a Hermitian matrix are real; q ≥ 1/d so the power is of a nonnegative number
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (A7) (proof of Theorem 1), p. 7

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (A7) (proof of Theorem 1), arXiv:2609.03944v3, p. 7. A sharp spectral bound on the third
moment: for every Hermitian `A` with `Tr A = 1` and `Tr(A²) = q`,
`Tr(A³) ≤ T_d(q) := 3q/d − 2/d² + (d − 2)/√(d(d − 1)) · (q − 1/d)^{3/2}`. Stated for every
dimension `d ≥ 2` (the paper's `d = 2^n`, `n ≥ 1`, are instances). -/
theorem eq_A7 (d : ℕ) (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (htr : A.trace = 1) :
    (A * A * A).trace.re ≤
      3 * (A * A).trace.re / d - 2 / (d : ℝ) ^ 2 +
        ((d : ℝ) - 2) / Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) *
          ((A * A).trace.re - 1 / d) ^ (3 / 2 : ℝ) := by sorry

end StabPolytopeMagic
