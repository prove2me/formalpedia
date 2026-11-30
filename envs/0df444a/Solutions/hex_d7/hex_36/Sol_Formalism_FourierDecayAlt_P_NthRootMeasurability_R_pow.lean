-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NthRootMeasurability.R_pow
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:28:07.534007+00:00
-- url     : https://prove2.me/submissions/5584668f-c9d8-4704-8586-6bf79a941682

import Definitions.hex_68.hex_16.Def_Formalism_HermitianCurvature_LatticeHerglotzBound
import Definitions.hex_7c.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootPushforwardDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NthRootMeasurability
open Formalism.FourierDecayAlt.crystallineComparison
namespace Formalism.FourierDecayAlt.P.NthRootMeasurability
theorem _root_.solution (s k : ℕ) (hs : s ≠ 0) (w : ℂ) : R s k w ^ s = w := by
  unfold R zeta
  rw [mul_pow, ← pow_mul, mul_comm k s, pow_mul, (Complex.isPrimitiveRoot_exp s hs).pow_eq_one,
    one_pow, one_mul, Complex.cpow_nat_inv_pow w hs]
end Formalism.FourierDecayAlt.P.NthRootMeasurability
