-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5.moduleSection_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:04:02.345872+00:00
-- url     : https://prove2.me/submissions/c61a7496-3b9d-461d-b0da-49c32c6cb478

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_70.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_GaussianWeightRealNonneg
import Definitions.hex_16.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_KernelMeasureBoundAndMeasurability
import Definitions.hex_f8.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsoluteConvergenceHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv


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
theorem _root_.solution (t : {x : ℝ // 0 < x}) (a : IdeleGroup F) :
    (moduleSection (w0 F) t * a)⁻¹ = moduleSection (w0 F) t⁻¹ * a⁻¹ := by
  rw [mul_inv, map_inv]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
