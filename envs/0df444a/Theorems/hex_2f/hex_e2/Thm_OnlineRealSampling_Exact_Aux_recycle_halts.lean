-- Prove2me | Theorems.hex_2f.hex_e2.Thm_OnlineRealSampling_Exact_Aux_recycle_halts
-- name    : OnlineRealSampling.Exact.Aux.recycle_halts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:35.108759+00:00
-- url     : https://prove2.me/theorems/2fe2d795-3840-445e-b70b-05dbba708153
-- title:
--   Recycle halts on outputs of positive mass
-- statement:
--   Let $F$ be a CDF with a valid oracle and let $X$ satisfy $f(X)>0$. Then the call $\mathrm{Recycle}(F,(Z,M),\Delta,X,(B_1,\dots,B_r))$ of Algorithm 3 halts on every fair-bit stream, for all inputs $Z,M,\Delta,r$ and bits.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Algorithm 3 lines 22–33 and Proposition 3.2

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- `Recycle` halts whenever the output `X` has positive mass. -/
theorem recycle_halts (w : ℕ) (O : CDFOracle) (hO : O.Valid) (Z M Δ X r bs : ℕ)
    (hX : 0 < pmf O.F X) (ω : ℕ → Bool) :
    (recycle w).Halts O.toOracleAccess w ω (RecState.init Z M Δ X r bs) := by sorry
end OnlineRealSampling.Exact.Aux
