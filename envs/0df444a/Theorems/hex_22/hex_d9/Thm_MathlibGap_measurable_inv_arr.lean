-- Prove2me | Theorems.hex_22.hex_d9.Thm_MathlibGap_measurable_inv_arr
-- name    : MathlibGap.measurable_inv_arr
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:15.958879+00:00
-- url     : https://prove2.me/theorems/22d94d80-9db5-519c-b843-ff8d625eb93f
-- title:
--   Matrix inversion is measurable
-- statement:
--   The map $M \mapsto M^{-1}$ on $p \times p$ real arrays is measurable for the product $\sigma$-algebra. Mathlib sets $M^{-1} = 0$ when $M$ is singular, and the statement holds with that convention.

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

lemma measurable_inv_arr (p : ℕ) :
    Measurable (fun M : Fin p → Fin p → ℝ => Matrix.of.symm ((Matrix.of M)⁻¹)) := by sorry

end MathlibGap
