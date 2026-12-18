-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CtMulSplit.ctMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:52.474384+00:00
-- url     : https://prove2.me/submissions/2044768c-b6c0-4d85-8f50-53e5a3da10e2

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_2a.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHeckeStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Theorems.hex_42.hex_c5.Thm_GlobalTheory_CompanionTheory_CtMulSplit_twist_mul
import Theorems.hex_31.hex_19.Thm_GlobalTheory_CompanionTheory_CtMulSplit_mconv_twist
import Theorems.hex_6a.hex_33.Thm_GlobalTheory_CompanionTheory_CtMulSplit_isHk_of_isHecke
import Theorems.hex_fa.hex_be.Thm_GlobalTheory_CompanionTheory_CtMulSplit_lconv_eq_gconv
import Theorems.hex_76.hex_29.Thm_GlobalTheory_CompanionTheory_CtMulSplit_ct_gconv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_twist_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c6.hex_50.Thm_GlobalTheory_UnitLemma_Desc_twist_mul
import Theorems.hex_cc.hex_70.Thm_GlobalTheory_UnitLemma_Unr_IsUnrExt_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtMulSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.CtMulSplit
theorem _root_.solution : CtMul := by
  intro E _ _ _ n a ha w hw μ hμ f g hf hg
  have hU : UL n w = ⊤ := if_pos hw
  funext m
  set h := Nat.add_sub_cancel' ha with hh
  let c : GLw a w × GLw (n - a) w → ℂ := fun m =>
    (μ ((-1) ^ (a * (n - a)) * GeneralLinearGroup.det m.1 ^ (n - a) * GeneralLinearGroup.det m.2 ^ a) : ℂ)
  have hc0 : ∀ m, c m ≠ 0 := fun m => Units.ne_zero _
  have hcm : ∀ x y, c (x * y) = c x * c y := fun x y => by
    show ((μ _ : ℂˣ) : ℂ) = _
    rw [twist_mul a (n - a) w μ hμ x y]
    rfl
  have hfun : ∀ F : UL n w → ℂ, ctMu h w μ F = fun m => c m * ct h w (fun y => F (toSub (UL n w) y)) m :=
    fun F => rfl
  rw [hfun f, hfun g, mconv_twist c hc0 hcm, hfun, lconv_eq_gconv hU]
  show c m * _ = _
  rw [ct_gconv h w (isHk_of_isHecke hU hf) (isHk_of_isHecke hU hg)]
end GlobalTheory.CompanionTheory.CtMulSplit
