-- Prove2me | solution 1 for Formalism.FG.FormalGroupCoefficients.lin_subst
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:15:05.329351+00:00
-- url     : https://prove2.me/submissions/183830fb-fae4-4f12-ab23-624b761e4881

import Definitions.hex_3c.hex_07.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FunctionalEquationHomVector
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_8a.hex_aa.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_GroupV
import Theorems.hex_42.hex_58.Thm_Formalism_FG_FormalGroupCoefficients_cc_pderiv
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_d0.hex_6c.Thm_Formalism_G_LogP_constantCoeff_subst_of_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v
open Formalism Formalism.FG Formalism.FG.FormalGroupCoefficients
open MvPowerSeries Formalism.G Formalism.LT
variable {R : Type u} [CommRing R]
namespace Formalism.FG.FormalGroupCoefficients
theorem _root_.solution {σ τ : Type*} [Fintype σ] [Finite τ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ j, constantCoeff (a j) = 0) (g : MvPowerSeries σ R) (i : τ) :
    coeff (Finsupp.single i 1) (g.subst a) =
      ∑ j, coeff (Finsupp.single j 1) g * coeff (Finsupp.single i 1) (a j) := by
  rw [← cc_pderiv, Formalism.G.LogCR.pderiv_subst ha, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, cc_pderiv, Formalism.G.LogP.constantCoeff_subst_of_zero _ ha, cc_pderiv]
end Formalism.FG.FormalGroupCoefficients
