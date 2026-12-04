-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.cf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:23.897552+00:00
-- url     : https://prove2.me/submissions/01354e28-d91b-4938-9c70-6e227160f143

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_39.hex_ec.Thm_Formalism_L2_PairingIndexBounds_Xf_exp_pi_int
import Theorems.hex_20.hex_d9.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exp_pi_int
import Theorems.hex_d2.hex_ee.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_exp_pi_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (T : Tor D) (x y : VC D N N') (Q : ℕ) (b : ℤ) (h : (Q : ℝ) * (Hf D T x y).im = b) :
    Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf T x y ^ Q = (-1 : ℂ) ^ (-b) := by
  unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf
  rw [← Complex.exp_nat_mul, ← exp_pi_int (-b)]
  congr 1
  have h' : (Q : ℂ) * ((Hf D T x y).im : ℂ) = (b : ℂ) := by exact_mod_cast h
  push_cast
  linear_combination (-(Real.pi : ℂ) * Complex.I) * h'
end Formalism.L2.PairingIndexBounds.Xf
