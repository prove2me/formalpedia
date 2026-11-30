-- Prove2me | Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
-- name    : EthierKurtz.K2aux.intervalIntegrable_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:06.913529+00:00
-- url     : https://prove2.me/theorems/40d32f30-68ff-43b1-9f9a-0702b1be02c3
-- title:
--   Continuous functionals of càdlàg paths are interval integrable
-- statement:
--   Let $E$ be a proper normed group with its Borel $\sigma$-algebra, and let $y:[0,\infty)\to E$ be a càdlàg path: right-continuous everywhere, with a left limit at every $t>0$. Then for every continuous $g:E\to\mathbb R$ and all real $a,b$, the function
--
--   $$
--   v\mapsto g\big(y(v^+)\big),\qquad v^+=\max(v,0),
--   $$
--
--   is interval integrable on $[a,b]$ with respect to Lebesgue measure.
--
--   The point is that a càdlàg path is bounded on compact intervals and Borel measurable. This is what makes the time integrals $\int_s^t Gf(X_u)\,du$ and $\int_0^t b(X_u)\,du$ along càdlàg paths well defined.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem intervalIntegrable_path {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    (a b : ℝ) : IntervalIntegrable (fun v : ℝ => g (y v.toNNReal)) volume a b := by sorry
