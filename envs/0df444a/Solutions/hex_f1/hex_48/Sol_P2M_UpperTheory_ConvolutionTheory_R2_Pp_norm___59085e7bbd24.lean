-- Prove2me | solution 1 for P2M_UpperTheory_ConvolutionTheory_R2_Pp_norm___59085e7bbd24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:50:19.908127+00:00
-- url     : https://prove2.me/submissions/74eec0b0-1182-436b-a456-f249fd6214eb

import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2.Pp
theorem _root_.solution (x : A F) : ‖ψ x‖ = 1 := Circle.norm_coe _
end UpperTheory.ConvolutionTheory.R2.Pp
