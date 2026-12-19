-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T13:45:21.93961+00:00
-- url     : https://prove2.me/submissions/43a6ea75-6e19-4de2-a4e6-1e23f4b064dd

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_a6.hex_bc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ImportsAlt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_SelFun_Level_level
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne
namespace UpperTheory.HilbertEisensteinWeightOne
theorem _root_.solution (hP : SPois) (hI : SPois → SInt) (hG : SPois → SInt → SSmooth → SGrowth) (hS : SPois → SInt → SSmooth)
    (hL : SPois → SInt → SSmooth → SLeft) (hV : SPois → SInt → SSmooth → SLevel) (hO : SPois → SInt → SSmooth → SOpen) (hC : SPois → SInt → SSmooth → SCent)
    (hK : SPois → SInt → SSmooth → SKfin) (hW : SPois → SInt → SSmooth → SWt) (hLo : SPois → SInt → SSmooth → SLow) (hZ : SPois → SInt → SSmooth → SZfin)
    (hE : SPois → SInt → SSmooth → SExp) (hM : SPois → SInt → SSmooth → SSmul) : HilbertEisOne := by
  have hI' := hI hP
  have hS' := hS hP hI'
  intro F _ _ _ ω c hfin hodd hcond hram
  have H : Hyp ω c := ⟨hfin, hodd, hcond, hram⟩
  obtain ⟨C₀, L, hC₀, hexp⟩ := hE hP hI' hS' F ω c H
  have hs := hS' F ω c H
  let φ : UpperTheory.V.TR.Sm F 2 := ⟨Eis ω (Phi c), hs⟩
  have hlev : ∀ w, φ ∈ UpperTheory.V.Hi.fixd (locSm F w) (K1 w (c w)) := by
    intro w k hk
    refine Subtype.ext (funext fun g => ?_)
    exact hV hP hI' hS' F ω c H w k hk g
  have hcent := hC hP hI' hS' F ω c H
  have hwt := hW hP hI' hS' F ω c H hs
  have hlow := hLo hP hI' hS' F ω c H hs
  have hol : IsHol 1 c ω φ :=
    { aut := ⟨hL hP hI' hS' F ω c, hO hP hI' hS' F ω c H hs, hK hP hI' hS' F ω c H hs, hZ hP hI' hS' F ω c hfin φ hcent hwt hlow,
        hG hP hI' hS' F ω c H⟩
      level := hlev
      cent := hcent
      wt := hwt
      low := hlow }
  have hM' := hM hP hI' hS' F ω c 1 φ C₀⁻¹ (inv_ne_zero hC₀)
  refine ⟨C₀⁻¹ • φ, C₀⁻¹ * L, hM'.1 hol, ?_⟩
  have h2 := hM'.2 _ _ hexp
  convert h2 using 2
  rw [← mul_assoc, inv_mul_cancel₀ hC₀, one_mul]
end UpperTheory.HilbertEisensteinWeightOne
