-- Prove2me | Theorems.hex_39.hex_e6.Thm_Sendov_sendov_center
-- name    : Sendov.sendov_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T20:04:45.518649+00:00
-- url     : https://prove2.me/theorems/39e67ab0-0994-5288-a1a3-110cba1336b2
-- title:
--   Sendov: sendov center
-- statement:
--   **The conjecture at `a = 0`.**  `p'(a)` two ways gives `(∏ⱼ qⱼ)(∏ⱼ (a - zⱼ)) = n`.  At
--   `a = 0` the second factor is `∏ⱼ zⱼ` up to sign, so both factors have norm at most one and
--   `n ≤ 1` — impossible for `n ≥ 2`.  No polar or origin estimate is involved.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Interior.lean#L125-L159
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Interior.lean#L125-L159

import Definitions.hex_12.hex_36.Def_Sendov_Analytic_OriginExact
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_2a.hex_e0.Def_Sendov_Analytic_LowDegree
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Definitions.hex_46.hex_ff.Def_Sendov_Reduction_Main
import Definitions.hex_74.hex_96.Def_Sendov_Interior
set_option autoImplicit false
open Sendov
open Polynomial
open Complex (I)

theorem Sendov.sendov_center {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) (hp0 : p.eval 0 = 0) :
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ‖ < 1 := by sorry
