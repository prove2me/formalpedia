-- Prove2me | Theorems.hex_02.hex_8d.Thm_ExpProductFormula_eq_149
-- name    : ExpProductFormula.eq_149
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:13.138063+00:00
-- url     : https://prove2.me/theorems/028de60c-c3d9-5138-b2d5-af9d6855f866
-- title:
--   Eq. (149): Z = Tr e^{−β(A+B)} = lim_{n→∞} Tr(e^{−(β/n)A}e^{−(β/n)B})ⁿ
-- statement:
--   For square complex matrices $A,B$ indexed by any finite type (for the transverse Ising model (148), the $\sigma^z$ basis of spin configurations) and real $\beta$: $\operatorname{Tr}(e^{-(\beta/n)A}e^{-(\beta/n)B})^n\to\operatorname{Tr}e^{-\beta(A+B)}=Z$ as $n\to\infty$.
--
--   Differences from the source:
--   - generalization: A, B of the transverse Ising model (148), trace in the σᶻ basis → arbitrary square complex matrices over any finite index type; reason: specializes to (148); the trace is basis independent, and the sums over {σ_i} in (149) are the trace in the σᶻ basis
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (149), p. 19

import Mathlib

set_option autoImplicit false

open NormedSpace Filter Topology Matrix

namespace ExpProductFormula

/-- Eq. (149) (arXiv:math-ph/0506007v1, p. 19). Suzuki–Trotter transformation of the partition
function: for square complex matrices `A, B` (for the transverse Ising model (148), indexed by
the `σᶻ` basis of spin configurations) and real `β`,
`Z = Tr e^{−β(A+B)} = lim_{n→∞} Tr (e^{−(β/n)A} e^{−(β/n)B})ⁿ`. -/
theorem eq_149 {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (β : ℝ) :
    Tendsto (fun n : ℕ => trace ((exp ((-(β / n)) • A) * exp ((-(β / n)) • B)) ^ n)) atTop
      (𝓝 (trace (exp ((-β) • (A + B))))) := by sorry

end ExpProductFormula
