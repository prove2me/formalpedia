-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.inv_pow_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:06:18.745372+00:00
-- url     : https://prove2.me/submissions/f2c3769c-c790-43f5-a252-4512c6e9aafa

import Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
import Definitions.hex_0c.hex_86.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ExistsDecayBoundTwo
import Definitions.hex_0a.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SigmaFinitePosRealMeasure
import Definitions.hex_37.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_FiniteSupportOfHyp
import Definitions.hex_3b.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinModuleSectionInv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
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
open scoped Matrix SchwartzMap ContDiff
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution {p w K : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hK : 0 ≤ K) (h : p ≤ K * w) (k : ℕ) :
    ((1 + w) ^ k)⁻¹ ≤ (K + 1) ^ k * ((1 + p) ^ k)⁻¹ := by
  have h1 : 1 + p ≤ (K + 1) * (1 + w) := by nlinarith
  have hpos : 0 < (1 + p) ^ k := by positivity
  calc ((1 + w) ^ k)⁻¹ = (K + 1) ^ k * (((K + 1) * (1 + w)) ^ k)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (K + 1) ^ k * ((1 + p) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hpos (pow_le_pow_left₀ (by positivity) h1 k)) (by positivity)
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
