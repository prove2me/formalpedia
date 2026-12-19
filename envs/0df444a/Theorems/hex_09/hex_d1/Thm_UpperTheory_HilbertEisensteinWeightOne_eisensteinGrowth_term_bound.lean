-- Prove2me | Theorems.hex_09.hex_d1.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinGrowth_term_bound
-- name    : UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.term_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:51:29.389645+00:00
-- url     : https://prove2.me/theorems/09d17952-0b38-5a93-89b0-1e0420b75156
-- title:
--   eisenstein Growth: term bound
-- statement:
--   The eisenstein Growth construction uses the term bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L64-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L64-L202

import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsPInfModuleSection
import Definitions.hex_ba.hex_38.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinInvModuleSectionMul
import Definitions.hex_f4.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinGrowth
import Theorems.hex_87.hex_81.Thm_CCRuleCW_term_bound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_60.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_R_term_bound
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_db.hex_b3.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Hyp_term_bound
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f8.hex_7a.Thm_Formalism_InvariantFactorPaths_G7_ETerm_term_bound
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_77.hex_89.Thm_Formalism_L2_Th1_F_AnalyticIdentityTheoremsZetaFacts_term_bound
import Theorems.hex_96.hex_29.Thm_Formalism_LT_ExpP_term_bound
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.term_bound {D' : 𝓞 F} (hD'0 : D' ≠ 0) (m₁ : ℕ) {Ca B : ℝ} (hB1 : 1 ≤ B)
    (hCa : ∀ x y : UpperTheory.V.TR.Rinf F,
      ‖arch x y‖ * ∏ v, ((max |x v| |y v|) ^ 2 * (1 + (max |x v| |y v|) ^ 2) ^ (2 * m₁)) ≤ Ca)
    (ξ : Fin 2 → F) (hξ : ξ ≠ 0) (hint : ∀ j, ∃ r : 𝓞 F, (D' : F) * ξ j = r)
    (a : Ideles F) (ha : ∀ v, ‖((a⁻¹ : Ideles F) : Ad F).1 v‖ ≤ B)
    (t : {r : ℝ // 0 < r}) (ht : 1 ≤ (t : ℝ)) (M M' : Matrix (Fin 2) (Fin 2) (Ad F)) (hM : M * M' = 1) :
    ‖arch (UpperTheory.V.TR.pInf F ((rowA ξ ᵥ* (((moduleSection (w0 F) t * a : Ideles F) : Ad F) • M)) 0))
        (UpperTheory.V.TR.pInf F ((rowA ξ ᵥ* (((moduleSection (w0 F) t * a : Ideles F) : Ad F) • M)) 1))‖ ≤
      Ca * |((Algebra.norm ℚ (D' : F) : ℚ) : ℝ)| ^ 2 *
        B ^ (2 * Fintype.card (InfinitePlace F) + 4 * Fintype.card (InfinitePlace F) * m₁) *
        ((t : ℝ) ^ 2)⁻¹ *
        (1 + mn M') ^ (2 * Fintype.card (InfinitePlace F) + 4 * Fintype.card (InfinitePlace F) * m₁) *
        ((∏ v, (1 + sig v (ξ 0) ^ 2)) ^ m₁)⁻¹ * ((∏ v, (1 + sig v (ξ 1) ^ 2)) ^ m₁)⁻¹ := by sorry
