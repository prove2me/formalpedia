-- Prove2me | Theorems.hex_2c.hex_8a.Thm_GongMSD_construction_4_20
-- name    : GongMSD.construction_4_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:47.089181+00:00
-- url     : https://prove2.me/theorems/2c8a40fc-7f60-5482-9eaf-33fa5cfa47a2
-- title:
--   Construction 4.20 — $21CS\to4CS$ at $d=3$ on $\mathbb P^2(\mathbb F_4)$
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$, on the 21 canonical representatives of $\mathbb P^2(\mathbb F_4)$ (Eq. (72)) the rows $\mathrm{ev}(X(Z^3+\omega Y^3)),\mathrm{ev}(Y(X^3+\omega Z^3)),\mathrm{ev}(Z(Y^3+\omega X^3)),\mathrm{ev}(XYZ^2)$ (logical) and $\mathrm{ev}(X),\mathrm{ev}(Y),\mathrm{ev}(Z)$ form an X-generator matrix satisfying Eq. (67) with $k=4$ and Z-distance $3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.20, p. 35

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 4.20** (`21CS → 4CS` at `d = 3`; arXiv:2608.09727v1, p. 35). For every `ω ∈ F_4`
with `ω² = ω + 1`, on the 21 canonical representatives of `P²(F_4)` the rows
`ev(X(Z³+ωY³)), ev(Y(X³+ωZ³)), ev(Z(Y³+ωX³)), ev(XYZ²)` (logical) and `ev(X), ev(Y), ev(Z)` form an
X-generator matrix satisfying Eq. (67) with `k = 4` and Z-distance `3`. -/
theorem construction_4_20 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat420 ω) 4 ∧ ThreeOrth (mat420 ω) 4 ∧ zDistance (mat420 ω) 4 = 3 := by sorry

end GongMSD
