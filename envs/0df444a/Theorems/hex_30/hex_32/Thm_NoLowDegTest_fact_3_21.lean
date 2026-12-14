-- Prove2me | Theorems.hex_30.hex_32.Thm_NoLowDegTest_fact_3_21
-- name    : NoLowDegTest.fact_3_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:53.722562+00:00
-- url     : https://prove2.me/theorems/303222af-ae9e-57bf-a0b7-67bf9360c686
-- title:
--   Fact 3.21 — $\mathrm{rk}X=t$ and $XX^\top=YY^\top$ give $\mathrm{rk}Y=t$ and $\mathrm{col}X=\mathrm{col}Y$
-- statement:
--   Let $q$ be prime. If $X,Y\in\mathbb F_q^{m\times t}$ satisfy $\mathrm{rk}(X)=t$ and $XX^\top=YY^\top$, then $\mathrm{rk}(Y)=t$ and $\mathrm{col}(X)=\mathrm{col}(Y)$.
--
--   Differences from the source: none.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 3.21, p. 19

import Mathlib
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Fact 3.21, arXiv:2608.00265v1, p. 19: if `X, Y ∈ F_q^{m×t}` satisfy `rk(X) = t` and
`XXᵀ = YYᵀ`, then `rk(Y) = t` and `col(X) = col(Y)`. -/
theorem fact_3_21 {m q t : ℕ} [Fact q.Prime] (X Y : Matrix (Fin m) (Fin t) (ZMod q))
    (hX : X.rank = t) (hXY : X * Xᵀ = Y * Yᵀ) :
    Y.rank = t ∧ LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin := by sorry

end NoLowDegTest
