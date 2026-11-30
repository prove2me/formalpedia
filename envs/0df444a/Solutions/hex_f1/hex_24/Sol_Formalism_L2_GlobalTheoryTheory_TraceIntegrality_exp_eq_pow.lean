-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exp_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:37.115676+00:00
-- url     : https://prove2.me/submissions/e9644412-b7ca-4ca3-a86d-f7c7f25fac80

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (T d : ℕ) (hT : 0 < T) :
    Real.exp (-((d : ℤ) : ℝ) * Real.log T) = (1 / Real.sqrt T) ^ (2 * d) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [pow_mul, div_pow, one_pow, Real.sq_sqrt hT'.le, neg_mul, Real.exp_neg, Int.cast_natCast,
    Real.exp_nat_mul, Real.exp_log hT', one_div_pow, one_div]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
