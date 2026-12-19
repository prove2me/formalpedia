-- Prove2me | solution 1 for UpperTheory.Esk.MinkowskiBoundLemmas.sum_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T17:16:35.722648+00:00
-- url     : https://prove2.me/submissions/886f59f0-ac2a-44a9-b16c-6927f7a501f8

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_64.hex_79.Thm_GlobalTheory_Mem_R3_DatApi_sum_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical
namespace UpperTheory.Esk.MinkowskiBoundLemmas
theorem _root_.solution (F : Type) [Field F] [NumberField F] (u : Ix F → ℤ) :
    IsIntegral ℤ (∑ i, (u i : F) * integralBasis F i) := by
  have : (∑ i, (u i : F) * integralBasis F i) ∈ integralClosure ℤ F :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
      (by rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _)
  exact this
end UpperTheory.Esk.MinkowskiBoundLemmas
