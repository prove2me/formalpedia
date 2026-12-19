-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Ci.killEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:54:29.280908+00:00
-- url     : https://prove2.me/submissions/6e799ae7-567e-454d-89bd-e417b6994e15

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_d9.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_KillLiftSingle
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
import Definitions.hex_97.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Points
import Definitions.hex_9d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PermOf
import Definitions.hex_8e.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_KillEx
import Theorems.hex_ea.hex_22.Thm_UpperTheory_ConvolutionTheory_Ci_killEx_listed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
noncomputable section
namespace UpperTheory.ConvolutionTheory.Ci
theorem _root_.solution :
    ParEx → KillEx := by
  intro hP F E _ _ _ _ _ _ _ n SE SF hS B B' _ _ b b' hb hb' L t hc hO
  exact killEx_listed hP F E n SE SF hS B B' b b' hb hb' L t hc (fun i => hO.1 _) fun i => hO.2 _
end UpperTheory.ConvolutionTheory.Ci
