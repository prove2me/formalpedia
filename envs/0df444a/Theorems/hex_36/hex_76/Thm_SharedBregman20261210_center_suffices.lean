-- Prove2me | Theorems.hex_36.hex_76.Thm_SharedBregman20261210_center_suffices
-- name    : SharedBregman20261210.center_suffices
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:33:59.846906+00:00
-- url     : https://prove2.me/theorems/3676025c-402b-56e0-baaa-4605a96a052a
-- title:
--   The center inequality suffices for the entire entropy curvature band
-- statement:
--   Under the interior-worst-state hypotheses of the shared entropy-mixture problem, put $p_{\rm tan}=M(u_*)^2/(M(u_*)+u_*M'(u_*))$ and $c_{\rm tan}=M'(u_*)/(M(u_*)+u_*M'(u_*))$. If
--   $$
--   (1+R_*)p_{\rm tan}+R_*\lambda\ge A_+(0),
--   $$
--   then the tangent profile $p_{\rm tan}/(1-c_{\rm tan}u)$ satisfies the full common rate bound $R_*$ for both loss envelopes on $[0,1)$. The statement connects the test at the center to global feasibility.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3. Author proof note, Sections 2.1–2.2, eqs. (4)–(5) (10 December 2026).

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.center_suffices
    (lower upper : Mixture) (penalty u : ℝ) (hpenalty : 0 < penalty)
    (ho : envelopesOrdered lower upper)
    (hu : worstInterior (mixtureSpread lower upper penalty) u)
    (hc : 0 ≤ centerResidual lower upper penalty (mixtureSpread lower upper penalty u)
      (tangentParameters lower upper u).1) :
    validSingleScale lower.curvature upper.curvature (entropyPenalty penalty)
      (mixtureSpread lower upper penalty u) (tangentParameters lower upper u).1
      (tangentParameters lower upper u).2 := by sorry
