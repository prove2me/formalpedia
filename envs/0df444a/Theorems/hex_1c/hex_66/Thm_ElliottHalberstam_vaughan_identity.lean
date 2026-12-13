-- Prove2me | Theorems.hex_1c.hex_66.Thm_ElliottHalberstam_vaughan_identity
-- name    : ElliottHalberstam.vaughan_identity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:40:57.425793+00:00
-- url     : https://prove2.me/theorems/1c663233-d2e1-5dd6-a5c0-a9d73dcba1aa
-- title:
--   Vaughan's identity
-- statement:
--   For all $U, V \ge 0$, as arithmetic functions,
--   $$\Lambda = \Lambda_{\le V} + \mu_{\le U} * \log - \mu_{\le U} * \Lambda_{\le V} * \zeta + \mu_{> U} * \Lambda_{> V} * \zeta,$$
--   where $f_{\le U}$ and $f_{>U}$ are $f$ restricted to $n \le U$ and $n > U$, $*$ is Dirichlet convolution and $\zeta$ is the constant function $1$.
--
--   _Role:_ splits $\psi(x,\chi)$ into type I and type II sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Vaughan.lean#L42-L55

import Mathlib
import Definitions.hex_d7.hex_33.Def_EH_Vaughan

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        - low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by sorry
