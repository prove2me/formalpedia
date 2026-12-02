-- Prove2me | Theorems.hex_3d.hex_4d.Thm_HKOT23_BHH_projection_product_replacement
-- name    : HKOT23.BHH.projection_product_replacement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:18.165402+00:00
-- url     : https://prove2.me/theorems/3d4d7455-79c5-53d1-9fdd-a7d43efc4cc0
-- title:
--   Replacing three factors in a projection-product estimate
-- statement:
--   Let $\mathcal A$ be a normed ring and let $P,Q,R,X,Y,Z\in\mathcal A$. Suppose $\delta\in\mathbb R$ satisfies $\delta\le1$, $\|P\|\le1$, $\|Q-R\|\le1$, and
--   $$\|P-X\|\le\delta,\qquad\|Q-Y\|\le\delta,\qquad\|R-Z\|\le\delta.$$
--   Then
--   $$\|P(Q-R)\|\le\|X(Y-Z)\|+5\delta.$$
--
--   This perturbation estimate transfers a bound on explicit frame operators to nearby exact ground-space projections.
-- source:
--   Local proved source: [Solutions/HKOT23BHHProjectionReplacement.lean, lines 7–33](/home/krivi/internship/lean/Solutions/HKOT23BHHProjectionReplacement.lean:7) (source module Solutions.HKOT23BHHProjectionReplacement). Local perturbation lemma for replacing the three operators in BHH16 Eq. (73); BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.projection_product_replacement {A : Type*} [NormedRing A]
    (P Q R X Y Z : A) (δ : ℝ) (hδ : δ ≤ 1)
    (hP : ‖P‖ ≤ 1) (hQR : ‖Q-R‖ ≤ 1)
    (hPX : ‖P-X‖ ≤ δ) (hQY : ‖Q-Y‖ ≤ δ) (hRZ : ‖R-Z‖ ≤ δ) :
    ‖P*(Q-R)‖ ≤ ‖X*(Y-Z)‖+5*δ := by sorry
