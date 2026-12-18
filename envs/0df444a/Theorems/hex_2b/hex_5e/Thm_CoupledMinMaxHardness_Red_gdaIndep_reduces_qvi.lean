-- Prove2me | Theorems.hex_2b.hex_5e.Thm_CoupledMinMaxHardness_Red_gdaIndep_reduces_qvi
-- name    : CoupledMinMaxHardness.Red.gdaIndep_reduces_qvi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:33:34.091689+00:00
-- url     : https://prove2.me/theorems/2b5e8a08-fb58-5eba-86fb-eac73d5b7990
-- title:
--   GDAFixedPoint-Indep reduces to QuasiVI
-- statement:
--   GDAFixedPoint-Indep (Problem 7) reduces in polynomial time to QuasiVI (Problem 8).
--
--   Given a payoff $f$ with gradient circuit and independent constraints $g_1,g_2$ with relaxation $\nu>0$, the reduction builds the QuasiVI instance on $z=(x,y)\in[0,1]^{2d}$ with the operator $F(z) = (\nabla_x f(\bar z),\,-\nabla_y f(\bar z))$, where $\bar z$ is $z$ clipped to the cube, the correspondence
--
--   $$
--   Q^\nu(\tilde x,\tilde y) = K_1^\nu(\tilde y)\times K_2^\nu(\tilde x),
--   $$
--
--   written with one linear row per bilinear constraint piece, the same relaxation $\nu$, and accuracy $\epsilon=\alpha^2/2$. By Lemma C.2, a solution of the QuasiVI is an $\alpha$-approximate fixed point of the separately projected GDA map. This is the second part of Theorem B.4 (together with the membership of QuasiVI).
--
--   **Formalization Note** Search problems, reductions and PPAD are the published `TetrisHard.Rows.SearchProblem`, `CardinalMatching.SearchReduces` and `QuasiStrictNE.PPAD`; `linVIHub` is the published hub problem (LinVI at accuracy $1/288$ against single-coordinate deviations with $\|D\|_1,\|D\|_\infty\le 1$, $d\ge1$).
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem B.4 (p. 27); Lemma C.2

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.Red

/-- GDAFixedPoint-Indep reduces to QuasiVI (Theorem B.4, second part: the operator
`(∇ₓf, −∇_y f)` on the correspondence `K₁^ν(y) × K₂^ν(x)`, with Lemma C.2). -/
theorem gdaIndep_reduces_qvi :
    CardinalMatching.SearchReduces (gdaFixedPointIndep fun _ => True)
      (quasiVI fun _ => True) := by sorry

end CoupledMinMaxHardness.Red
