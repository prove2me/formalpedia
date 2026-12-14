-- Prove2me | solution 1 for TernaryGoldbach.MinorArcs.typeII_641_book_probe_clean
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T04:09:15.465293+00:00
-- url     : https://prove2.me/submissions/3844b48c-d86a-4c30-8407-7c22fb59c2c3

import Mathlib
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
open MeasureTheory
open scoped BigOperators Classical
open Real
open TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem solution {α x δ Q ρ θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) (hρ1 : ρ < 1) (hqρ : (q : ℝ) ≤ ρ * Q) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVA : (V : ℝ) ≤ θ * |δ| * q) (hAU : θ * |δ| * q ≤ x / U)
    (hθ : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ θ * |δ| * q) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeII α x U V‖ ≤
      4 * x * √(2 / |δ| / (2 * Nat.totient q)) * √((Real.log (x / (U * (θ * |δ| * q))) +
        Real.log c * (Real.log (Real.log (x / U / c)) -
          Real.log (Real.log (θ * |δ| * q / c)))) *
        (0.15107 * Real.log (x / (U * (θ * |δ| * q))) + 0.0231 + 2 * zeta3 * √(x / (θ * |δ| * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (2 * |δ| * q) + x ^ 2 / (16 * (1 - ρ) * Q)) * (2 / 3 *
        (Real.log (θ * |δ| * q) * √(Real.log (θ * |δ| * q)) - Real.log V * √(Real.log V))) +
        √(1 / (2 * (1 - ρ))) * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (θ * |δ| * q)) * √(θ * |δ| * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  exact typeII_641 hq hcop h2α hδQ hδ8 hx hQx hρ1 hqρ hU hV hVA hAU hθ
