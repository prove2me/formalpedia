-- Prove2me | Theorems.hex_43.hex_51.Thm_PrivCapNonAdd_depol_capC_eq
-- name    : PrivCapNonAdd.depol_capC_eq
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-13T19:03:31.508374+00:00
-- url     : https://prove2.me/theorems/43513c38-6c44-5d28-ae46-5346c1ad5718
-- title:
--   Classical capacity of the $d$-dimensional depolarizing channel (King 2003)
-- statement:
--   For every $q \in (0, 1)$ and integer $d \ge 2$, let $\mathcal{D}_q(\rho) = (1 - q)\rho + \frac{q}{d} I_d$ be the $d$-dimensional depolarizing channel. Then its classical capacity $C(\mathcal{D}_q) = \sup_{n \ge 1} \chi(\mathcal{D}_q^{\otimes n})/n$ equals its single-shot Holevo capacity:
--   $$C(\mathcal{D}_q) = \log_2 d + \left(1 - q + \frac{q}{d}\right)\log_2\left(1 - q + \frac{q}{d}\right) + (d - 1)\frac{q}{d}\log_2\frac{q}{d}.$$
-- source:
--   C. King, The capacity of the quantum depolarizing channel, IEEE Trans. Inform. Theory 49 (2003), 221-229, arXiv:quant-ph/0204172, Theorem 1 (p. 222); K. Li, A. Winter, X. Zou, G.-C. Guo, arXiv:0903.4308v2, p. 3.

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- King (2003), arXiv:quant-ph/0204172, Theorem 1: for the `d`-dimensional depolarizing channel
`𝒟_q(ρ) = (1 - q) ρ + (q / d) I_d` with `0 < q < 1` and `2 ≤ d`, the classical capacity is
`C(𝒟_q) = log₂ d - H(1 - q + q/d, q/d, ..., q/d)`. -/
theorem depol_capC_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d) :
    (depol q d).capC = Real.logb 2 d -
      (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2 := by sorry

end PrivCapNonAdd
