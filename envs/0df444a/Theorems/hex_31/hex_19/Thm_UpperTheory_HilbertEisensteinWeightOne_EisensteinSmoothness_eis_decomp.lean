-- Prove2me | Theorems.hex_31.hex_19.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_eis_decomp
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.eis_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:31:53.88104+00:00
-- url     : https://prove2.me/theorems/311953ed-2f13-5a6f-9b3a-40047f669163
-- title:
--   Eisenstein Smoothness: eis decomp
-- statement:
--   The Eisenstein Smoothness construction uses the eis decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ContDiffOnOfContDiffAtOne.lean#L128-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ContDiffOnOfContDiffAtOne.lean#L128-L175

import Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Definitions.hex_0d.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PolyVHasTemperateGrowth
import Definitions.hex_0c.hex_86.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ExistsDecayBoundTwo
import Definitions.hex_0a.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SigmaFinitePosRealMeasure
import Definitions.hex_f7.hex_de.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinInfGLMulVec
import Definitions.hex_eb.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AestronglyMeasurableColumnWeight
import Definitions.hex_3b.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinModuleSectionInv
import Definitions.hex_3c.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsFiniteMeasureRestrictFd
import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
set_option linter.unusedSectionVars false
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.eis_decomp (χ : HChar F) (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) {C : ℂ}
    (hC : ∀ h : GA F 2, thetaS (Phi c) h = C * ((absD h)⁻¹ : ℝ) * thetaT (PhiH c) h)
    (y : GL (Fin 2) (UpperTheory.V.TR.Rinf F))
    (h1 : Integrable (fun q => kap1 χ c g q * archS F (B1 (w1 g q) (UpperTheory.V.TR.toL y.val)))
      (μS F {t | 1 ≤ (t : ℝ)}))
    (h2 : Integrable (fun q => kap2 χ c g q * archS F (B2 (w2 g q) (UpperTheory.V.TR.toL (y⁻¹).val)))
      (μS F {t | (t : ℝ) < 1})) :
    Eis χ (Phi c) (g * UpperTheory.V.TR.infGL F 2 y) =
      ((absD (g * UpperTheory.V.TR.infGL F 2 y) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ q, kap1 χ c g q * archS F (B1 (w1 g q) (UpperTheory.V.TR.toL y.val)) ∂μS F {t | 1 ≤ (t : ℝ)} +
        C * (((absD (g * UpperTheory.V.TR.infGL F 2 y))⁻¹ : ℝ) : ℂ) *
          ((absD (g * UpperTheory.V.TR.infGL F 2 y) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ q, kap2 χ c g q * archS F (B2 (w2 g q) (UpperTheory.V.TR.toL (y⁻¹).val)) ∂μS F {t | (t : ℝ) < 1} := by sorry
