-- Prove2me | solution 1 for GlobalTheory.PsCo.Cw2a.t_coefM_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:19:58.80795+00:00
-- url     : https://prove2.me/submissions/57ffb4ea-25e7-4416-b5b0-abd4661e2642

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftPderivNoneCoeff
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffPartialDerivMuEqSuccMul
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_optionEquivLeft_pderiv_none_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a
namespace GlobalTheory.PsCo.Cw2a
theorem _root_.solution : T_coefM_pderiv := by
  intro n L k s
  simp only [coefM, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    Polynomial.lcoeff_apply, AlgEquiv.toLinearMap_apply]
  exact GlobalTheory.optionEquivLeft_pderiv_none_coeff k s
end GlobalTheory.PsCo.Cw2a
