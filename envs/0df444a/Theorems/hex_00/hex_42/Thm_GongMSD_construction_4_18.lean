-- Prove2me | Theorems.hex_00.hex_42.Thm_GongMSD_construction_4_18
-- name    : GongMSD.construction_4_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:52.696943+00:00
-- url     : https://prove2.me/theorems/00425457-cc12-5f44-821b-034499e6a7b0
-- title:
--   Construction 4.18 — $12CS\to1CS$ at $d=3$ off the Hermitian curve in $\mathbb P^2(\mathbb F_4)$, maximal
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$, the printed matrix (71) (one logical row, three stabilizer rows, 12 columns) is an X-generator matrix satisfying Eq. (67) with $k=1$ and Z-distance $3$. Its stabilizer columns are 12 pairwise distinct points of $\mathbb P^2(\mathbb F_4)$ off the Hermitian curve $Y^2Z+YZ^2=X^3$, column $c$ being $(X:Y:Z)=(g_{4c}:g_{3c}:g_{2c})$. The space of $v$ with $\sum_ig_{ai}g_{bi}v_i=0$ for all stabilizer rows $a,b$ has dimension $6$, and no second logical row can be added (no $v$ makes the matrix with logical rows $g_1,v$ satisfy Eq. (67) with $k=2$).
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
--   - reading: stabilizer rows "ev(X), ev(Y), ev(Z)" on the 12 points → the printed rows 2, 3, 4 are the coordinates $Z$, $Y$, $X$ of the 12 off-curve points; reason: read as $(X,Y,Z)$ the first printed column $(0,0,1)$ lies on the curve; read as $(Z,Y,X)$ all 12 columns are off the curve; the span (and every claim) is unchanged; the Lean keeps the printed matrix
--   - reading: "one cannot add more than one logical row" → no vector $v$ completes the matrix to one satisfying Eq. (67) with two logical rows; reason: evidence/chk_f4b.py confirms
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.18, p. 33

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.18** (`12CS → 1CS` at `d = 3`; arXiv:2608.09727v1, pp. 33-34). For every
`ω ∈ F_4` with `ω² = ω + 1`, the printed matrix (71) is an X-generator matrix satisfying Eq. (67) with
`k = 1` and Z-distance `3`; its stabilizer rows evaluate the coordinates of 12 distinct points of
`P²(F_4)` off the Hermitian curve `Y²Z + YZ² = X³` (column `c` is the point
`(X:Y:Z) = (g_{4c} : g_{3c} : g_{2c})`); the space `{v : Σ_i g_{ai} g_{bi} v_i = 0` for all stabilizer
rows `a, b}` has dimension 6; and no second logical row can be added. -/
theorem construction_4_18 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat418 ω) 1 ∧ ThreeOrth (mat418 ω) 1 ∧ zDistance (mat418 ω) 1 = 3 ∧
      (∀ c : Fin 12, ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] ≠ 0 ∧
        mat418 ω 2 c ^ 2 * mat418 ω 1 c + mat418 ω 2 c * mat418 ω 1 c ^ 2 ≠ mat418 ω 3 c ^ 3) ∧
      (∀ c c' : Fin 12, (∃ l : BinField 2, l ≠ 0 ∧
          ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] = l • ![mat418 ω 3 c', mat418 ω 2 c', mat418 ω 1 c']) →
        c = c') ∧
      Module.finrank (BinField 2)
          (orthSpace (Submodule.span (BinField 2)
            {u | ∃ a b : Fin 4, 1 ≤ a.val ∧ 1 ≤ b.val ∧ u = mat418 ω a * mat418 ω b})) = 6 ∧
      ∀ v : Fin 12 → BinField 2, ¬ ThreeOrth (mat418ext ω v) 2 := by sorry

end GongMSD
