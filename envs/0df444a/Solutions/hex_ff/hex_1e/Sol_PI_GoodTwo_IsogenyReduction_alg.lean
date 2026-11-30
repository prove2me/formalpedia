-- Prove2me | solution 1 for PI.GoodTwo.IsogenyReduction.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:12.108373+00:00
-- url     : https://prove2.me/submissions/87ffeb9c-c07a-4948-b0f8-5db305f52ca0

import Definitions.hex_fb.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_DeuringScale
import Definitions.hex_57.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_TwoIsogenyDiscriminantRatioCubic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexConjugate
open PI PI.GoodTwo
open PI.GoodTwo.IsogenyReduction
namespace PI.GoodTwo.IsogenyReduction
theorem _root_.solution (e g2 g3 : ℂ) (h : g3 = 4 * e ^ 3 - g2 * e) (hd : g2 ^ 3 - 27 * g3 ^ 2 ≠ 0) :
    ((60 * e ^ 2 - 4 * g2) ^ 3 - 27 * (g3 + 84 * e ^ 3 - 7 * g2 * e) ^ 2
      + 16 * (g2 ^ 3 - 27 * g3 ^ 2)) ^ 3 =
    1728 * g2 ^ 3 / (g2 ^ 3 - 27 * g3 ^ 2) *
      ((60 * e ^ 2 - 4 * g2) ^ 3 - 27 * (g3 + 84 * e ^ 3 - 7 * g2 * e) ^ 2) *
      (g2 ^ 3 - 27 * g3 ^ 2) ^ 2 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd]
  subst h
  ring
end PI.GoodTwo.IsogenyReduction
