-- Prove2me | Theorems.hex_3a.hex_6b.Thm_CityMYCom_my_binding
-- name    : CityMYCom.my_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:36.968774+00:00
-- url     : https://prove2.me/theorems/3a6b5dba-0440-599a-b3ad-8626378e77ed
-- title:
--   The Morimae–Yamakawa commitment is statistically binding
-- statement:
--   For a state generator $k\mapsto\varphi_k\in\mathbb{C}^d$ ($d\ge1$, nonempty key set $K$, unit vectors), every honest-binding attack $(\tau,U)$ on the Morimae–Yamakawa commitment succeeds with probability
--   $$\bigl\|(|\psi_1\rangle\langle\psi_1|\otimes1)(1\otimes U)|\psi_0\rangle|\tau\rangle\bigr\|^2\le\frac{2|K|}{d}.$$
--   So the commitment is statistically binding when $|K|\ll d$. The optimum is $|K|/d$; the factor $2$ is not optimal.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369

import Mathlib
import Definitions.hex_6a.hex_8f.Def_CityMYCom

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder
open CityQCom CityPRS

/-- **The Morimae–Yamakawa commitment is statistically binding** (Morimae–Yamakawa, CRYPTO
2022). For a valid state generator `G` with `d ≥ 1` and nonempty key set, every valid
honest-binding attack `A` on `myCom G` succeeds with probability at most `2|K|/d`
(the optimum is `|K|/d`, attained by orthonormal states; the factor `2` is not optimal). -/
theorem my_binding {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : StateGen K d) (hG : G.IsValid) (A : BindAttack (K ⊕ Fin d)) (hA : A.IsValid) :
    bindAdv (myCom G) A ≤ 2 * (Fintype.card K : ℝ) / d := by
  sorry

end CityMYCom
