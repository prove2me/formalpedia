-- Prove2me | Theorems.hex_02.hex_32.Thm_LL_ReflectBox1201_thirteen_box_zero_unique
-- name    : LL_ReflectBox1201.thirteen_box_zero_unique
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T12:38:25.393161+00:00
-- url     : https://prove2.me/theorems/0232f8d1-062c-5974-80cd-d7697fa1053d
-- title:
--   At most one zero of $L(s,\chi)$ in the low box, modulus 13
-- statement:
--   Let $q=13$ and $\chi$ a primitive Dirichlet character modulo $q$. If $\rho$ and $\sigma$ are zeros of $L(s,\chi)$ with $0<\Re\rho,\Re\sigma<1$ and $0<\Im\rho,\Im\sigma\le1$, then $\rho=\sigma$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897, Section 4.6, page 56; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex DirichletCharacter
open scoped ComplexConjugate
open Filter Topology Set

namespace LL_ReflectBox1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_box_zero_unique (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ σ : ℂ) (hρ : LFunction χ ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hρi0 : 0 < ρ.im) (hρi1 : ρ.im ≤ 1) (hσ : LFunction χ σ = 0) (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1) (hσi0 : 0 < σ.im) (hσi1 : σ.im ≤ 1) : ρ = σ := by sorry
end LL_ReflectBox1201
