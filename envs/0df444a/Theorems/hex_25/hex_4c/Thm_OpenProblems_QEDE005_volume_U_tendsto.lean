-- Prove2me | Theorems.hex_25.hex_4c.Thm_OpenProblems_QEDE005_volume_U_tendsto
-- name    : OpenProblems.QEDE005.volume_U_tendsto
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-29T01:50:36.29588+00:00
-- url     : https://prove2.me/theorems/254cdeb6-824c-50b8-a724-210444feae90
-- title:
--   QED-E005: area of the unit superellipse tends to 4
-- statement:
--   Let $U_p=\{(x,y)\in\mathbb{R}^2: |x|^p+|y|^p<1\}$ for $p\ge 2$. Then the Lebesgue area of $U_p$ satisfies
--   $$
--   \lim_{p\to\infty}|U_p|=4,
--   $$
--   the area of the open square $(-1,1)^2$, which is the increasing union of the sets $U_p$.
--
--   This is the area-convergence half of QED-E005. Together with the eigenvalue limit $\lambda_1(U_p)\to\pi^2/2$ it yields $\Lambda(p)=\lambda_1(U_p)|U_p|\to 2\pi^2$.
--
--   **Formalization Note** The area is `(MeasureTheory.volume (OpenProblems.QEDE005.U p)).toReal`; the sets `U p` are bounded, so the extended nonnegative volume is finite and `.toReal` is the ordinary area.
-- source:
--   QED open problem QED-E005, https://floration.github.io/QED/#QED-E005 (limit clause); the limit is the area 4 of the square (-1,1)².

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005

namespace OpenProblems.QEDE005
noncomputable section
open MeasureTheory

theorem volume_U_tendsto :
    Filter.Tendsto (fun p : ℝ => (volume (U p)).toReal) Filter.atTop (nhds 4) := by sorry

end
end OpenProblems.QEDE005
