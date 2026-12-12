-- Prove2me | Theorems.hex_0b.hex_e1.Thm_SelfTestG5_lemma_B_4
-- name    : SelfTestG5.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:24.967551+00:00
-- url     : https://prove2.me/theorems/0be1813f-9998-59f4-bc05-3c30e75a42cc
-- title:
--   Lemma B.4 — three agreement and one disagreement residual give $\|RC\phi+h\|\le2a+b$
-- statement:
--   Let $h,\phi$ be vectors and $z_\pm=\pm h+\phi$; let $J_A,R,R'$ be Alice reflections and $C,D'$ Bob reflections (a reflection is a self-adjoint unitary). Suppose $\|J_Az_--z_+\|\le b$ and each of $(R-C)z_-$, $(R'-C)z_-$, $(R+D')z_+$, $(R'-D')z_-$ (B.40) has norm at most $a$. Then
--
--   $$\|RC\phi+h\|\le2a+b.$$
--
--   Stated on any complex Hilbert space, with each of $J_A,R,R'$ commuting with each of $C,D'$.
--
--   Differences from the source:
--   - generalization: Alice reflections and Bob reflections on $H_A\otimes H_B\otimes H_E$ (acting on different tensor factors) → reflections on any complex Hilbert space, each of $J_A,R,R'$ commuting with each of $C,D'$; reason: operators $X\otimes I$ and $I\otimes Y$ commute, so the paper's setting is a special case
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma B.4, p. 22

import Mathlib

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma B.4** (arXiv:2609.24349v1, p. 22). Let `h, ϕ` be vectors, `z± = ±h + ϕ`, let
`J_A, R, R′` be Alice reflections and `C, D′` Bob reflections (self-adjoint unitaries; each Alice
reflection commutes with each Bob reflection). If `‖J_A z₋ − z₊‖ ≤ b` and each of
`(R − C)z₋`, `(R′ − C)z₋`, `(R + D′)z₊`, `(R′ − D′)z₋` (B.40) has norm at most `a`, then
`‖RCϕ + h‖ ≤ 2a + b`. Stated on any complex Hilbert space. -/
theorem lemma_B_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (h ϕ : H) (JA R R' C D' : H →L[ℂ] H)
    (hJA : IsSelfAdjoint JA ∧ JA * JA = 1) (hR : IsSelfAdjoint R ∧ R * R = 1)
    (hR' : IsSelfAdjoint R' ∧ R' * R' = 1) (hC : IsSelfAdjoint C ∧ C * C = 1)
    (hD' : IsSelfAdjoint D' ∧ D' * D' = 1)
    (hJC : Commute JA C) (hJD : Commute JA D') (hRC : Commute R C) (hRD : Commute R D')
    (hR'C : Commute R' C) (hR'D : Commute R' D') (a b : ℝ)
    (hb : ‖JA (-h + ϕ) - (h + ϕ)‖ ≤ b)
    (h1 : ‖(R - C) (-h + ϕ)‖ ≤ a) (h2 : ‖(R' - C) (-h + ϕ)‖ ≤ a)
    (h3 : ‖(R + D') (h + ϕ)‖ ≤ a) (h4 : ‖(R' - D') (-h + ϕ)‖ ≤ a) :
    ‖R (C ϕ) + h‖ ≤ 2 * a + b := by sorry

end SelfTestG5
