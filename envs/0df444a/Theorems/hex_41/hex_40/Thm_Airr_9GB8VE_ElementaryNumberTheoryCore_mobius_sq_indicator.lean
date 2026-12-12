-- Prove2me | Theorems.hex_41.hex_40.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_sq_indicator
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_sq_indicator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:53:22.838685+00:00
-- url     : https://prove2.me/theorems/4140ee56-6486-506e-9159-ae6dee4b6e33
-- title:
--   Mobius sq indicator: Theorem D6 (Möbius Squarefree Indicator Identity): For every `n ≥ 1`,
-- statement:
--   Theorem D6 (Möbius Squarefree Indicator Identity): For every `n ≥ 1`,
--       `∑_{d : d^2 ∣ n} μ(d) = 1` if `n` is squarefree and `0` otherwise.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_sq_indicator` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2498-L2523

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_sq_indicator (n : Nat) (hn : 1 ≤ n) :
    sum1ToInt (fun d => if d * d ∣ n then mobius d else 0) n =
    if isSquarefreeBool n then 1 else 0 := by sorry
