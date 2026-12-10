-- Prove2me | Theorems.hex_00.hex_88.Thm_GongMSD_construction_4_5
-- name    : GongMSD.construction_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:06.284475+00:00
-- url     : https://prove2.me/theorems/00880358-e26d-5252-bfd3-775e706287e9
-- title:
--   Construction 4.5 — $9CCZ\to1CCZ$ at $d=3$: the padded RS matrix (49)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$, the matrix (49): $(0\,|\,\mathrm{ev}(x^2))$ logical, $(1\,|\,\mathrm{ev}(x))$, $(0\,|\,\mathrm{ev}(1))$ on $(0,\alpha,\dots,\alpha^6,1)$ is an X-generator matrix with $1$ logical rows, satisfies Eq. (41), and has Z-distance $3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.5, p. 28

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.5** (`9CCZ → 1CCZ` at `d = 3`, p. 28, matrix (49); arXiv:2608.09727v1). For every `α ∈ F_8` with `α³ = α + 1`, matrix (49). The matrix is an X-generator
matrix with `1` logical rows, satisfies Eq. (41), and has Z-distance `3`. -/
theorem construction_4_5 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat45 α) 1 ∧ Eq41 (mat45 α) 1 ∧ zDistance (mat45 α) 1 = 3 := by sorry

end GongMSD
