-- Prove2me | Theorems.hex_1e.hex_44.Thm_PeskirShiryaev_SharpInequalities_boundConstant_endpoints
-- name    : PeskirShiryaev.SharpInequalities.boundConstant_endpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:14:56.715709+00:00
-- url     : https://prove2.me/theorems/1e4417bb-2e0a-4252-88f6-0a752c87a75f
-- title:
--   Adjacent branches of the logarithmic bound constants agree
-- statement:
--   Fix $c>1$ and put $v_*=\frac{c}{e(c-1)}$, $u_*=1+\frac{1}{e^c(c-1)}$ and $s_*=\frac{c}{c-1}$. The branches of the constants (19.2.28) and (19.2.45) agree at the break points:
--
--   1. at $x=v_*$: $$\frac{c^2}{e(c-1)}=c\,v_*\log\frac{c}{v_*(c-1)};$$
--   2. at $x=u_*$: $$u_*=u_*+(1-u_*)\log(u_*-1)-(c+\log(c-1))(u_*-1);$$
--   3. at $x=s_*$: $$s_*+(1-s_*)\log(s_*-1)-(c+\log(c-1))(s_*-1)=c\,s_*\log\frac{c}{s_*(c-1)}.$$
--
--   Hence $x\mapsto W_{\log}(x;c)$ and $x\mapsto W_+(x;c)$ are continuous on $[0,\infty)$; the middle identity expresses that $u_*$ is where the diagonal value $V_{+,*}(s,s)$ of (19.2.38) stops being constant, $\log(u_*-1)=-c-\log(c-1)$, cf. (19.2.40).
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, eqs. (19.2.28), (19.2.40), (19.2.45), printed pp. 278-282

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem boundConstant_endpoints (c : ℝ) (hc : 1 < c) :
    c ^ 2 / (Real.exp 1 * (c - 1)) =
        c * vStar c * Real.log (c / (vStar c * (c - 1))) ∧
    uStar c = uStar c + (1 - uStar c) * Real.log (uStar c - 1)
        - (c + Real.log (c - 1)) * (uStar c - 1) ∧
    sStar c + (1 - sStar c) * Real.log (sStar c - 1)
        - (c + Real.log (c - 1)) * (sStar c - 1) =
      c * sStar c * Real.log (c / (sStar c * (c - 1))) := by sorry

end PeskirShiryaev.SharpInequalities
