-- Prove2me | Theorems.hex_27.hex_50.Thm_PiNormality_TaylorDenominator_log_lcmUpto_le
-- name    : PiNormality.TaylorDenominator.log_lcmUpto_le
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:15:53.043439+00:00
-- url     : https://prove2.me/theorems/275047dc-9a46-5a7c-84c2-d38b93ec19b6
-- title:
--   A uniform bound on the logarithm of a least common multiple
-- statement:
--   For every nonnegative integer $n$, the logarithm of $\operatorname{lcm}(1,\ldots,n)$ is at most $4n\log 2$. This gives a common exponential bound for the Taylor denominators.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchTaylorDenominator.lean#L14-L51

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator

theorem PiNormality.TaylorDenominator.log_lcmUpto_le (n : ℕ) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ logConstant * n := by sorry
