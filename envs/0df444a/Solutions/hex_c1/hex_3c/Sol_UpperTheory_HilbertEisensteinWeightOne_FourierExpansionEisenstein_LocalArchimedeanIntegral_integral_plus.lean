-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.integral_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T18:54:46.463483+00:00
-- url     : https://prove2.me/submissions/1665e629-6687-43be-8047-d3349481c4ca

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
import Theorems.hex_73.hex_3d.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_gauss_split
import Theorems.hex_c2.hex_66.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_hasDerivAt_phiP
import Theorems.hex_cc.hex_fd.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_phiP_strictMonoOn
import Theorems.hex_62.hex_71.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_phiP_image
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_53.hex_5d.Thm_Formalism_L2_Ker_KapChoice_pi_ne_zero
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_d8.hex_62.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_Cris_ChernExists_exp_add
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_77.hex_2c.Thm_GlobalTheory_MatrixGaussian_integral_gaussian
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Set Filter
open GroundTheory.Global GroundTheory.Global.IdeleGroup InfinitePlace InfinitePlace.Completion Formalism.L2.Host UpperTheory.V.Sd
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
theorem _root_.solution {y M : ℝ} (hy : 0 < y) (hM : 0 < M) :
    ∫ x in Ioi (0 : ℝ), (y + M / x ^ 2) * Real.exp (-Real.pi * ((x * y) ^ 2 + (M / x) ^ 2)) =
      Real.exp (-2 * Real.pi * M * y) := by
  have h1 : ∀ x ∈ Ioi (0 : ℝ), (y + M / x ^ 2) * Real.exp (-Real.pi * ((x * y) ^ 2 + (M / x) ^ 2)) =
      Real.exp (-2 * Real.pi * M * y) * (|y + M / x ^ 2| • Real.exp (-Real.pi * (phiP y M x) ^ 2)) := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.1 hx).ne'
    rw [gauss_split hx0, abs_of_pos (by positivity), smul_eq_mul, phiP]
    rw [show -Real.pi * ((x * y - M / x) ^ 2 + 2 * M * y) = -2 * Real.pi * M * y + -Real.pi * (x * y - M / x) ^ 2 by ring,
      Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  have h2 := integral_image_eq_integral_abs_deriv_smul (f := phiP y M) (f' := fun x => y + M / x ^ 2)
    (s := Ioi 0) measurableSet_Ioi (fun x hx => (hasDerivAt_phiP y M (mem_Ioi.1 hx).ne').hasDerivWithinAt)
    (phiP_strictMonoOn hy hM).injOn (fun u => Real.exp (-Real.pi * u ^ 2))
  rw [← h2, phiP_image hy hM, Measure.restrict_univ, integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one,
    mul_one]
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
