-- Prove2me | solution 1 for DeGiorgi.john_nirenberg_iteration_ofReal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:03.818166+00:00
-- url     : https://prove2.me/submissions/ab92942f-d341-49bd-8c8e-a5e37035754b

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    ENNReal.ofReal θ ^ n = ENNReal.ofReal (θ ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, ih, pow_succ, ← ENNReal.ofReal_mul (pow_nonneg hθ n)]
end DeGiorgi
