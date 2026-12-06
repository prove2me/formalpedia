-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DCalcDH.poly_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:39.722786+00:00
-- url     : https://prove2.me/submissions/445497c9-1a36-4799-9fb0-45ca027b4096

import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
import Definitions.hex_b3.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_PowMulExpLeHalfExp
import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD
import Theorems.hex_ba.hex_f3.Thm_UpperTheory_Reformulated_B_P6_r23b_PositivityTheory_Rg_Sw_Glob_DCalcDH_poly_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcDH
open DCalcH DCalcBH
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DCalcDH
theorem _root_.solution (N : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ N * Real.exp (-(a * x)) ≤ C * Real.exp (-(a / 2 * x)) :=
  _root_.UpperTheory.Reformulated.B.P6.r23b.PositivityTheory.Rg.Sw.Glob.DCalcDH.poly_exp N a ha
end PositivityTheory.Rg.Sw.Glob.DCalcDH
