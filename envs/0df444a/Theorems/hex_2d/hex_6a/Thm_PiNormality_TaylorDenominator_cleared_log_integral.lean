-- Prove2me | Theorems.hex_2d.hex_6a.Thm_PiNormality_TaylorDenominator_cleared_log_integral
-- name    : PiNormality.TaylorDenominator.cleared_log_integral
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:15:53.050396+00:00
-- url     : https://prove2.me/theorems/2d6ac0c4-1777-584a-9f80-8adeaa96b57f
-- title:
--   An integral multiple of the truncated logarithm
-- statement:
--   Multiplying the truncation before degree $T$ of the logarithm series by $\operatorname{lcm}(1,\ldots,T-1)$ gives a polynomial with integer coefficients.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchTaylorDenominator.lean#L53-L72

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator

theorem PiNormality.TaylorDenominator.cleared_log_integral (T : ℕ) :
    Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * PowerSeries.trunc T (PowerSeries.log ℂ) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).range := by sorry
