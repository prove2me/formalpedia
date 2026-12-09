-- Prove2me | Theorems.hex_34.hex_59.Thm_HKOT23_FiniteDecoder_exact_dyadic_powered_column
-- name    : HKOT23.FiniteDecoder.exact_dyadic_powered_column
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:25.654801+00:00
-- url     : https://prove2.me/theorems/345956a7-8b90-5955-8fec-372c1fc0415b
-- title:
--   Exact normalized column of the dyadic estimator power
-- statement:
--   The fixed-point real and imaginary values of the selected Gaussian-integer column are precisely the corresponding column of the scaled continuous linear operator raised to the specified power.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Theorems.hex_2d.hex_68.Thm_section5_integer_power_operator
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
open Matrix ContinuousLinearMap InnerProductSpace

open Classical in
theorem HKOT23.FiniteDecoder.exact_dyadic_powered_column {d : ℕ} (T : Section5IntegerMatrix d) (q v : ℕ) (j : Fin d)
    (hj : ∀ i, (T.power v).columnScore i ≤ (T.power v).columnScore j) :
    let A := T.dyadicOperator q
    (∀ i, ‖(A^v) (section5_coordinate_ket i)‖ ≤ ‖(A^v) (section5_coordinate_ket j)‖) ∧
      WithLp.toLp 2 (fun i : Fin d =>
        ((T.power v).re i j : ℂ)/(2:ℂ)^(q*v) +
          Complex.I * (((T.power v).im i j : ℂ)/(2:ℂ)^(q*v))) =
        (A^v) (section5_coordinate_ket j) := by sorry
