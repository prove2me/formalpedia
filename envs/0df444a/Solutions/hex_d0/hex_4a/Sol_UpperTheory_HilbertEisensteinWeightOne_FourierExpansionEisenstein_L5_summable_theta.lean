-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5.summable_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:37:42.019669+00:00
-- url     : https://prove2.me/submissions/bdccc5f1-2568-4339-b3f8-59f3cbe3b980

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_70.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_GaussianWeightRealNonneg
import Definitions.hex_16.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_KernelMeasureBoundAndMeasurability
import Definitions.hex_f8.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsoluteConvergenceHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_78.hex_32.Thm_GlobalTheory_TorsionFieldExt_comp_injective
import Theorems.hex_88.hex_6d.Thm_GroundTheory_Global_summable_norm_smul_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
set_option linter.unusedSectionVars false
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
theorem _root_.solution {G : Ad F → ℂ} (hG : G ∈ schwartzBruhat F) (b : IdeleGroup F) :
    Summable fun ξ : Fˣ => ‖G (b • algebraMap F (Ad F) (ξ : F))‖ :=
  (summable_norm_smul_algebraMap b hG).comp_injective Units.val_injective
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
