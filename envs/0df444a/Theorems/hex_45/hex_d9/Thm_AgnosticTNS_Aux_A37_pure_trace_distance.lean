-- Prove2me | Theorems.hex_45.hex_d9.Thm_AgnosticTNS_Aux_A37_pure_trace_distance
-- name    : AgnosticTNS.Aux.A37.pure_trace_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:47:10.215466+00:00
-- url     : https://prove2.me/theorems/45d9365c-d855-592e-950e-1980f26f6770
-- title:
--   Pure-state trace distance $\||\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\|_1=2\sqrt{1-|\langle\psi|\hat\psi\rangle|^2}$ (A.37)
-- statement:
--   This is Equation (A.37) of Caro–McHugh–Strelchuk: the trace distance between two pure states is determined by their overlap.
--
--   Let $\mathcal H=\mathbb C^{\iota}$ be a finite-dimensional Hilbert space and let $|\psi\rangle,|\hat\psi\rangle\in\mathcal H$ be unit vectors. Then
--   $$
--   \bigl\|\,|\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\,\bigr\|_1=2\sqrt{1-|\langle\psi|\hat\psi\rangle|^2},
--   $$
--   where $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ is the trace norm.
--
--   In the paper this identity converts infidelity guarantees into trace-norm guarantees: a target infidelity $\alpha$ corresponds to trace-norm error $\epsilon=2\sqrt\alpha$, i.e. $\alpha=\epsilon^2/4$, which is how the copy bound (A.36) of the logarithmic-depth learner of [LCH25] is rewritten as (A.38) in Remark A.3. The inequality "$\le$" is also the step (3.3) used to deduce (6.58).
--
--   **Formalization Note** States are vectors `ι → ℂ` with $\sum_x|u_x|^2=1$; $|u\rangle\langle u|$ is `vecMulVec u (star u)`, $\langle u|v\rangle$ is `star u ⬝ᵥ v`, and the trace norm is `WildeQIT.traceNorm`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.1, Remark A.3, Eq. (A.37), p.70

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix

namespace AgnosticTNS.Aux.A37

theorem pure_trace_distance {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ)
    (hu : ∑ x, ‖u x‖ ^ 2 = 1) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    WildeQIT.traceNorm (vecMulVec u (star u) - vecMulVec v (star v)) =
      2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) := by sorry

end AgnosticTNS.Aux.A37
