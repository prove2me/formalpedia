-- Prove2me | Theorems.hex_14.hex_60.Thm_WeakCosmicCensorship_pd3_jac34_comm
-- name    : WeakCosmicCensorship.pd3_jac34_comm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:46:04.224897+00:00
-- url     : https://prove2.me/theorems/1460d175-9139-5f48-a467-b221ef54418f
-- title:
--   Commuting slice derivatives of the Jacobian
-- statement:
--   Let $\iota:\mathbb{R}^3\to\mathbb{R}^4$ be a twice continuously differentiable embedding, and let $J^A{}_a(x)=\partial_a\iota^A(x)$ be its Jacobian.  Then the mixed slice derivatives of each Jacobian entry commute:
--   $$\partial_a J^A{}_b(x)=\partial_b J^A{}_a(x).$$
--
--   This is Clairaut’s theorem applied to the coordinate functions of the embedding.  It is the input that makes the covariant derivative of the Jacobian symmetric in its two slice directions, hence the torsion-free property used by the Gauss formula.
-- source:
--   Wald, General Relativity (1984), ch. 3; standard Clairaut theorem for $C^2$ functions.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by sorry
end WeakCosmicCensorship
