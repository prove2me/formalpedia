-- Prove2me | solution 1 for Formalism.CohomologicalDescent.E.recursion_inputs_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:17.341306+00:00
-- url     : https://prove2.me/submissions/4796f083-a2be-4e16-babc-2a8c79b1a02c

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_0c.hex_c2.Thm_Formalism_CohomologicalDescent_E_cloud_exceptional
import Theorems.hex_4a.hex_ea.Thm_Formalism_CohomologicalDescent_E_thick_exceptional
import Theorems.hex_16.hex_3f.Thm_Formalism_CohomologicalDescent_E_thin_exceptional
import Theorems.hex_a1.hex_87.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_seventh_recursion_eq_a_of_small_prime
import Theorems.hex_03.hex_c8.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_shape_t_real_holds
import Theorems.hex_68.hex_dd.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_sizeData_boundW_of_le_seventh_recursion
import Theorems.hex_83.hex_d5.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_widths_real_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
theorem solution : InputsRec7E := by
  intro hI hC P hH hL ι _ _ W hW hcard hSp
  refine ⟨hcard, hSp, ?_, sizeData_boundW_of_le_seventh_recursion W P hH hL hW _ (fun _ _ => le_rfl),
    thin_exceptional hI hC P hH hL ι W hW _, thick_exceptional hI hC P hH hL ι W hW _,
    cloud_exceptional hI hC P hH hL ι W hW _, shape_t_real_holds P hH hL ι W hW _,
    widths_real_holds P ι W hW _⟩
  intro l _ hc
  exact (seventh_recursion_eq_a_of_small_prime W P l hc).le
